import MatrixCompletion.SamplingBase

/-! # Uniform sampling without replacement

Local LYM counts adjacent pairs of nested masks and shows that the fraction
of bad masks decreases with their size. Averaging over the Bernoulli mask
size then transfers the failure bound to a fixed number of observations.
-/

namespace MatrixCompletion.Sampling
noncomputable section
open Finset Classical
open scoped FinsetFamily

variable {α : Type*} [Fintype α]

/-- Probability of `E` on a uniform `m`-element subset, for `m ≤ Fintype.card α`. -/
def fixedSuccess (m : ℕ) (E : Finset α → Prop) : ℝ :=
  (((powersetCard m univ).filter E).card : ℝ) / (Fintype.card α).choose m

theorem fixedSuccess_nonneg (m : ℕ) (E : Finset α → Prop) :
    0 ≤ fixedSuccess m E := by
  unfold fixedSuccess
  positivity

theorem fixedSuccess_compl {m : ℕ} (hm : m ≤ Fintype.card α) (E : Finset α → Prop) :
    fixedSuccess m (fun s => ¬ E s) = 1 - fixedSuccess m E := by
  have hc : ((Fintype.card α).choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have h := @Finset.filter_card_add_filter_neg_card_eq_card _ (powersetCard m univ) E _
    (fun s => Classical.propDecidable (¬ E s))
  rw [card_powersetCard, card_univ] at h
  unfold fixedSuccess
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, div_eq_iff hc, one_mul]
  exact_mod_cast h

/-- A hereditary event becomes less likely as the size of a uniform subset grows. -/
theorem fixedSuccess_antitone [DecidableEq α] {E : Finset α → Prop} (hE : Antitone E) :
    Antitone (fun m => fixedSuccess m E) := by
  apply antitone_nat_of_succ_le
  intro k
  let A := (powersetCard (k+1) univ).filter E
  have size : (A : Set (Finset α)).Sized (k+1) :=
    fun s hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2
  have sub : ∂ A ⊆ (powersetCard k univ).filter E := by
    intro t ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size.shadow ht⟩, ?_⟩
    obtain ⟨s, hs, x, _, rfl⟩ := mem_shadow_iff.mp ht
    exact hE (erase_subset x s) (mem_filter.mp hs).2
  exact (local_lubell_yamamoto_meshalkin_inequality_div (Nat.succ_ne_zero k) size).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

private def mass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p ^ k * (1-p) ^ (n-k) * n.choose k

private theorem mass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), mass n p k = 1 := by
  unfold mass
  rw [← add_pow, add_sub_cancel, one_pow]

private theorem mass_shift (n k : ℕ) (p : ℝ) :
    mass n.succ p (k+1) * ((k+1 : ℕ) : ℝ) = (p * n.succ) * mass n p k := by
  have h : (n.succ.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) =
      (n.succ : ℝ) * n.choose k := by exact_mod_cast (Nat.succ_mul_choose_eq n k).symm
  unfold mass
  rw [mul_assoc (_ * _) _ _, h, pow_succ, Nat.succ_sub_succ_eq_sub]
  ring

private theorem mass_mean (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), mass n p k * k = p * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = ∑ k ∈ range (n+1), (p * n.succ) * mass n p k := by
        exact sum_congr rfl fun k _ => mass_shift n k p
      _ = _ := by rw [← mul_sum, mass_sum, mul_one]

private theorem bern_layers (p : ℝ) (E : Finset α → Prop) :
    bernSuccess p E =
      ∑ k ∈ range (Fintype.card α + 1), mass (Fintype.card α) p k * fixedSuccess k E := by
  unfold bernSuccess
  rw [← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun k hk => ?_
  have hc : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  rw [← sum_filter]
  calc
    _ = ∑ _s ∈ (powersetCard k univ).filter E, p ^ k * (1-p) ^ (Fintype.card α - k) := by
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      unfold fixedSuccess mass
      field_simp

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n k : ℕ) :
    0 ≤ mass n p k :=
  mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp₁) _))
    (Nat.cast_nonneg _)

variable [DecidableEq α]

/-- The mass below the fixed-size cutoff is at least one half by Markov's
inequality. We use the pointwise bound `(m + 1 - k) * f m ≤ (m + 1) * f k`
for decreasing nonnegative `f`, which also covers the case `m = 0`. -/
private theorem fixed_antitone_le {m : ℕ} {p : ℝ} {E : Finset α → Prop}
    (hE : Antitone E) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hrate : 2 * p * (Fintype.card α : ℝ) ≤ m) :
    fixedSuccess m E ≤ 2 * bernSuccess p E := by
  let n := Fintype.card α
  let a := (m : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have hm := fixedSuccess_nonneg m E
  have havg : (a - p * n) * fixedSuccess m E ≤ a * bernSuccess p E := by
    calc
      _ = ∑ k ∈ range (n+1), (a * mass n p k - mass n p k * k) * fixedSuccess m E := by
        rw [← sum_mul, sum_sub_distrib, ← mul_sum, mass_sum, mul_one, mass_mean]
      _ ≤ ∑ k ∈ range (n+1), a * (mass n p k * fixedSuccess k E) := by
        refine sum_le_sum fun k _ => ?_
        have hw := mass_nonneg hp hp₁ n k
        by_cases h : k ≤ m
        · have hle := fixedSuccess_antitone hE h
          rw [← mul_assoc]
          exact (mul_le_mul_of_nonneg_right
            (sub_le_self _ (mul_nonneg hw (Nat.cast_nonneg k))) hm).trans
            (mul_le_mul_of_nonneg_left hle (mul_nonneg ha.le hw))
        · have hak : a ≤ k := by
            unfold a; exact_mod_cast (show m + 1 ≤ k by omega)
          rw [mul_comm (mass n p k) (k : ℝ)]
          exact (mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hak hw)) hm).trans
            (mul_nonneg ha.le (mul_nonneg hw (fixedSuccess_nonneg k E)))
      _ = _ := by rw [← mul_sum, bern_layers]
  have coeff : a ≤ 2 * (a - p * n) := by unfold a n; linarith
  apply le_of_mul_le_mul_left _ ha
  linarith only [havg, mul_le_mul_of_nonneg_right coeff hm]

/-- The failure probability for a uniform `m`-subset is at most twice the
Bernoulli failure probability if the expected Bernoulli count is at most `m/2`. -/
theorem fixed_failure_le {m : ℕ} {p : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hm : m ≤ Fintype.card α)
    (hrate : 2 * p * (Fintype.card α : ℝ) ≤ m) :
    1 - fixedSuccess m E ≤ 2 * (1 - bernSuccess p E) := by
  have anti : Antitone (fun s => ¬ E s) := fun _ _ h => mt (hE h)
  have hc : bernSuccess p (fun s => ¬ E s) = 1 - bernSuccess p E := by
    rw [eq_sub_iff_add_eq, bernSuccess, bernSuccess, ← sum_add_distrib]
    convert Fintype.sum_pow_mul_eq_add_pow α p (1-p) using 1
    · refine sum_congr rfl fun s _ => ?_
      by_cases he : E s <;> simp [he]
    · rw [add_sub_cancel, one_pow]
  rw [← fixedSuccess_compl hm, ← hc]
  exact fixed_antitone_le anti hp hp₁ hrate

/-- Uniform subsets favor increasing events as their size grows. -/
theorem fixedSuccess_mono {m k : ℕ} {E : Finset α → Prop} (hE : Monotone E)
    (hmk : m ≤ k) (hk : k ≤ Fintype.card α) :
    fixedSuccess m E ≤ fixedSuccess k E := by
  have anti : Antitone (fun s => ¬ E s) := fun _ _ h => mt (hE h)
  have h := fixedSuccess_antitone anti hmk
  dsimp only at h
  rw [fixedSuccess_compl hk, fixedSuccess_compl (hmk.trans hk)] at h
  linarith only [h]

/-- In the other direction, a Bernoulli sample of sufficiently large mean
captures at least half the success probability of a uniform `m`-subset.
For `k < m`, we bound the binomial weight of `k` by `m / (p * (n+1))`
times the weight of `k+1` in `n+1` trials. -/
theorem fixed_success_le {m : ℕ} {p : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hm : m ≤ Fintype.card α)
    (hrate : 2 * (m : ℝ) ≤ p * (Fintype.card α : ℝ)) :
    fixedSuccess m E ≤ 2 * bernSuccess p E := by
  let n := Fintype.card α
  let a := p * (n.succ : ℝ)
  have hfm := fixedSuccess_nonneg m E
  have hrate' : 2 * (m : ℝ) ≤ a := by
    unfold a n
    rw [Nat.cast_succ]
    linarith
  by_cases hzero : m = 0
  · subst m
    have h : fixedSuccess 0 E ≤ bernSuccess p E := by
      calc
        _ = ∑ k ∈ range (n+1), mass n p k * fixedSuccess 0 E := by
          rw [← sum_mul, mass_sum, one_mul]
        _ ≤ _ := by
          rw [bern_layers]
          refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (mass_nonneg hp hp₁ n k)
          exact fixedSuccess_mono hE (Nat.zero_le _) (Nat.le_of_lt_succ (mem_range.mp hk))
    linarith only [h, hfm]
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hrate'
  have havg : a * fixedSuccess m E ≤
      a * bernSuccess p E + (m : ℝ) * fixedSuccess m E := by
    calc
      _ = ∑ k ∈ range (n+1), a * mass n p k * fixedSuccess m E := by
        rw [← sum_mul, ← mul_sum, mass_sum, mul_one]
      _ ≤ ∑ k ∈ range (n+1), (a * (mass n p k * fixedSuccess k E) +
            mass n.succ p (k+1) * ((m : ℝ) * fixedSuccess m E)) := by
        refine sum_le_sum fun k hk => ?_
        have hw := mass_nonneg hp hp₁ n k
        have hw' := mass_nonneg hp hp₁ n.succ (k+1)
        by_cases h : m ≤ k
        · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hw' (mul_nonneg (Nat.cast_nonneg m) hfm))
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (fixedSuccess_mono hE h (Nat.le_of_lt_succ (mem_range.mp hk))) (mul_nonneg ha.le hw)
        · refine le_add_of_nonneg_of_le (mul_nonneg ha.le
            (mul_nonneg hw (fixedSuccess_nonneg k E))) ?_
          unfold a
          rw [← mass_shift, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (show k+1 ≤ m by omega)) hw') hfm
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, bern_layers]
        refine add_le_add le_rfl ?_
        have hsum : ∑ k ∈ range (n+1), mass n.succ p (k+1) ≤ 1 := by
          have h := mass_sum n.succ p
          rw [sum_range_succ'] at h
          exact le_trans (le_add_of_nonneg_right (mass_nonneg hp hp₁ n.succ 0)) h.le
        exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg m) hfm) hsum
  apply le_of_mul_le_mul_left _ ha
  linarith only [havg, mul_le_mul_of_nonneg_right hrate' hfm]

/-! Near saturation we compare the missing entries instead of the observed ones. -/

private theorem fixed_dual {m : ℕ} (hm : m ≤ Fintype.card α) (E : Finset α → Prop) :
    fixedSuccess (Fintype.card α - m) (fun s => ¬ E sᶜ) = 1 - fixedSuccess m E := by
  rw [← fixedSuccess_compl hm, fixedSuccess, fixedSuccess, Nat.choose_symm hm]
  congr 2
  refine card_bijective compl compl_bijective (fun s => ?_)
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_compl]
  have := card_le_univ s
  exact and_congr_left' (by omega)

private theorem bern_dual (p : ℝ) (E : Finset α → Prop) :
    bernSuccess (1-p) (fun s => ¬ E sᶜ) = 1 - bernSuccess p E := by
  let e : Finset α ≃ Finset α := ⟨compl, compl, compl_involutive, compl_involutive⟩
  rw [eq_sub_iff_add_eq, bernSuccess, bernSuccess, ← e.sum_comp, ← sum_add_distrib]
  convert Fintype.sum_pow_mul_eq_add_pow α p (1-p) using 1
  · refine sum_congr rfl fun s _ => ?_
    have he : e s = sᶜ := rfl
    by_cases h : E s <;>
      simp [he, h, card_compl, Nat.sub_sub_self (card_le_univ s), mul_comm]
  · rw [add_sub_cancel, one_pow]

private theorem fourth_power_split {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    2 * p ≤ 1 - (1-p)^4 ∨ 2 * (1-p)^4 ≤ 1-p := by
  have hz := sub_nonneg.mpr hp₁
  rcases le_total p (1/4) with h | h
  · left
    have hq : (3:ℝ)/4 ≤ 1-p := by linarith
    have hs : 2 ≤ 1 + (1-p) + (1-p)^2 + (1-p)^3 := by
      linarith [pow_le_pow_left₀ (by norm_num) hq 2, pow_le_pow_left₀ (by norm_num) hq 3]
    linarith [mul_le_mul_of_nonneg_left hs hp]
  · right
    have hq : 1-p ≤ (3:ℝ)/4 := by linarith
    have hs : 2 * (1-p)^3 ≤ 1 := by linarith [pow_le_pow_left₀ hz hq 3]
    linarith [mul_le_mul_of_nonneg_right hs hz]

/-- Transfer recovery even when the required mask is nearly full. -/
theorem fixed_failure_le_pow {m : ℕ} {p : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hm : m ≤ Fintype.card α)
    (hrate : (1 - (1-p)^4) * (Fintype.card α : ℝ) ≤ m) :
    1 - fixedSuccess m E ≤ 2 * (1 - bernSuccess p E) := by
  rcases fourth_power_split hp hp₁ with h | h
  · exact fixed_failure_le hE hp hp₁ hm
      ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hrate)
  · have mono : Monotone (fun s => ¬ E sᶜ) := fun _ _ hs => mt (hE (compl_le_compl hs))
    rw [← fixed_dual hm, ← bern_dual]
    apply fixed_success_le mono (by linarith) (by linarith) (Nat.sub_le _ _)
    rw [Nat.cast_sub hm]
    linarith only [hrate, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card α))]

/-- Transfer the opposite comparison, with the same fourth power of the
per-entry probability of missing a sample. -/
theorem fixed_success_le_pow {m : ℕ} {p : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hm : m ≤ Fintype.card α)
    (hrate : (m : ℝ) ≤ p * (Fintype.card α : ℝ)) :
    fixedSuccess m E ≤ 2 * bernSuccess (1 - (1-p)^4) E := by
  have hq : 0 ≤ (1-p)^4 := by positivity
  have hq₁ : (1-p)^4 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₁) (by linarith)
  rcases fourth_power_split hp hp₁ with h | h
  · apply fixed_success_le hE (by linarith) (by linarith) hm
    linarith only [hrate, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card α))]
  · have mono : Monotone (fun s => ¬ E sᶜ) := fun _ _ hs => mt (hE (compl_le_compl hs))
    have hd := bern_dual (1 - (1-p)^4) E
    rw [sub_sub_cancel] at hd
    have bound := fixed_failure_le mono hq hq₁ (Nat.sub_le (Fintype.card α) m) (by
      rw [Nat.cast_sub hm]
      linarith only [hrate, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card α))])
    rwa [fixed_dual hm, hd, sub_sub_cancel, sub_sub_cancel] at bound

end
end MatrixCompletion.Sampling
