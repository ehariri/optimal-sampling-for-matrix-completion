import MatrixCompletion.DeltaOne
import MatrixCompletion.DeltaIid
import MatrixCompletion.DeltaBound
import MatrixCompletion.NAConfidence

/-! # Counting and missed-row obstructions for independent draws -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k : ℕ} {δ : ℝ}

/-- The mask marginal of a successful iid experiment satisfies `Solves`.
The decoder still receives the full ordered record. -/
theorem iid_record_solves (P : Plan n m) (A : Decoder n m k)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ) (z : Scores n m) :
    ∃ w : Weight n m, IsLaw w ∧ Solves r δ z w ∧
      ∀ g : Sample n m → ℝ, (∑ Ω, w Ω * g Ω) =
        ∑ x : Fin k → Entry n m, (∏ t, (P z).prob (x t)) * g (univ.image x) := by
  let f (x : Fin k → Entry n m) := univ.image x
  let p (x : Fin k → Entry n m) := ∏ t, (P z).prob (x t)
  have nn (x) : 0 ≤ p x := prod_nonneg fun _ _ => (P z).nonneg _
  have total : ∑ x, p x = 1 := iid_total k _ (P z).mass
  let w (Ω : Sample n m) := ∑ x, if f x = Ω then p x else 0
  have avg (g : Sample n m → ℝ) : (∑ Ω, w Ω * g Ω) = ∑ x, p x * g (f x) := by
    simp only [w, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨w, ⟨fun Ω => sum_nonneg fun x _ => ite_nonneg (nn x) le_rfl, ?_⟩,
    ⟨_, inferInstance, f, p, nn, total, ?_, A z, ?_⟩, avg⟩
  · simpa only [mul_one, total] using avg (fun _ => 1)
  · intro E
    simpa only [chance, mul_ite, mul_one, mul_zero] using avg (fun Ω => if E Ω then 1 else 0)
  · intro X S hz
    simpa only [error, hz] using h X S

/-- The success bound from disjoint sign ambiguities applies to any rank
and any score profile shared by the family. -/
theorem iid_paired_bound (P : Plan n m) (A : Decoder n m k) (hr : 0 < r)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ)
    (F : PairedInputs n m) (z : Scores n m)
    (hz : ∀ b, ∃ S : CompactSVD (F.matrix b) r, scores S = z) :
    1 - δ ≤ Real.exp (-(∑ i, (1 - ∑ e ∈ F.cells i, (P z).prob e)^k) / 2) := by
  obtain ⟨w,hw,ok,avg⟩ := iid_record_solves P A h z
  refine (ok.payoff_bound hr F hz).trans ?_
  refine le_trans ?_ ((avg (survival F.cells)).le.trans (iid_survival (P z) k _ F.disj))
  exact sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (payoff_le_survival _ _) (hw.1 Ω)

private theorem expected_missed_rows (p : Law n m) (F : PairedInputs n m)
    (count : F.k = n) (hn : 0 < n) (k : ℕ) :
    (n:ℝ) * (1 - 1 / (n:ℝ))^k ≤ ∑ i, (1 - ∑ e ∈ F.cells i, p.prob e)^k := by
  let q (i : Fin F.k) := ∑ e ∈ F.cells i, p.prob e
  have hp : 0 < (n : ℝ) := by positivity
  have hq (i) : q i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have mass : ∑ i, q i ≤ 1 := by
    have ds : (↑(univ : Finset (Fin F.k)) : Set _).PairwiseDisjoint F.cells :=
      fun i _ j _ ne => F.disj i j ne
    rw [show (∑ i, q i) = ∑ e ∈ univ.biUnion F.cells, p.prob e from (sum_biUnion ds).symm]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have total : (∑ _ : Fin F.k, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, count, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  have j := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin F.k => (n:ℝ)⁻¹)
    (fun i => 1 - q i) (by intros; positivity) total (fun i _ => sub_nonneg.mpr (hq i)) k
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    (Fintype.card_fin F.k).trans count, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hp.ne', ← div_eq_inv_mul,
    ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm] at j
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) hp.le) j
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using one))
  · exact sub_le_sub_left (div_le_div_of_nonneg_right mass hp.le) _

/-- Row signs alone force a coupon-collection obstruction at every rank. -/
theorem iid_row_bound (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (P : Plan n m) (A : Decoder n m k)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ) :
    1 - δ ≤ Real.exp (-(n:ℝ) / 2 * (1 - 1 / (n:ℝ))^k) := by
  obtain ⟨F,⟨e,_⟩,good⟩ := row_family hr (hrm.trans hmn) hrm
  have count : F.k = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hz (b) : ∃ S : CompactSVD (F.matrix b) r, scores S = flat n m r := by
    obtain ⟨S,eq,_⟩ := good b
    exact ⟨S,eq⟩
  refine (iid_paired_bound P A hr h F _ hz).trans (Real.exp_le_exp.mpr ?_)
  linarith only [expected_missed_rows (P (flat n m r)) F count (hr.trans_le (hrm.trans hmn)) k]

private theorem bitSuccess_mono (d : ℕ) : Monotone (bitSuccess d) := by
  intro i j ij
  by_cases hi : i = 0
  · simp only [bitSuccess, if_pos hi]
    split <;> positivity
  rw [bitSuccess, bitSuccess, if_neg hi, if_neg (show j ≠ 0 by omega)]
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ij) (by positivity))

/-- Even without repetitions, each observation carries at most one sign
bit on the flat rank-one family. With zero draws the scale is unknown. -/
theorem one_iid_count (hm : 0 < m) (hmn : m ≤ n) (P : Plan n m) (A : Decoder n m k)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X 1, error P A S ≤ δ) :
    1 - δ ≤ bitSuccess (n+m-1) k := by
  obtain ⟨w,_,ok,avg⟩ := iid_record_solves P A h (flat n m 1)
  let p := P (flat n m 1)
  refine (one_success_count hm hmn ok).trans ((avg (fun Ω => bitSuccess (n+m-1) Ω.card)).le.trans ?_)
  calc
    _ ≤ ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * bitSuccess (n+m-1) k := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bitSuccess_mono _ ?_)
        (prod_nonneg fun _ _ => p.nonneg _)
      exact card_image_le.trans (by simp)
    _ = _ := by rw [← sum_mul, iid_total _ _ p.mass, one_mul]

/-- Two necessary conditions for the rank-one iid budget at arbitrary
confidence, including one-by-one matrices and zero draws. -/
theorem one_iid_lower (hm : 0 < m) (hmn : m ≤ n) (h : (k:ℝ) ∈ iidBudgets n m 1 δ) :
    1 - δ ≤ bitSuccess (n+m-1) k ∧
    1 - δ ≤ Real.exp (-(n:ℝ) / 2 * (1 - 1 / (n:ℝ))^k) := by
  obtain ⟨j,eq,P,A,good⟩ := h
  obtain rfl := Nat.cast_injective (R := ℝ) eq
  exact ⟨one_iid_count hm hmn P A good, iid_row_bound one_pos hm hmn P A good⟩

end
end MatrixCompletion.Nonadaptive
