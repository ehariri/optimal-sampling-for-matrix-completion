import MatrixCompletion.HigherImpRisk
import MatrixCompletion.HigherImpTail
import MatrixCompletion.DeltaBound
import MatrixCompletion.NAIncoherentJoint

/-! # Charging the success weight to the size of the observed mask -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax
variable {n m r K : ℕ} {μ : ℝ}

private theorem missed_decay (j : ℕ) (hn : n ≤ 8*j) :
    (1/2:ℝ)^j * ((n:ℝ)*n) ≤ 2^12 := by
  have grow (t : ℕ) : (t:ℝ)*t ≤ 4*(2:ℝ)^t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ,Nat.cast_succ]
      by_cases ht : 3 ≤ t
      · have g : (3:ℝ) ≤ t := by exact_mod_cast ht
        nlinarith only [ih,show 0 ≤ ((t:ℝ)-3) * (t+1) by exact mul_nonneg (by linarith) (by positivity)]
      interval_cases t <;> norm_num
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  have count : (n:ℝ) ≤ 8*j := by exact_mod_cast hn
  nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) count,grow j,
    show 0 ≤ (2:ℝ)^j by positivity]

/-- Either enough signs are missing to absorb the whole benchmark,
or the number of hit rectangles pays for the long dimension. -/
private theorem charge {X ρ : ℝ} (hX : 0 ≤ X) (area : X ≤ (n:ℝ)*n)
    (hρ : 0 < ρ) (limit : X ≤ 10*ρ*n*(r:ℝ)^2) (many : n ≤ 4*K)
    (B : Fin K → Sample n m) (Ω : Sample n m) (J : Finset (Fin K)) :
    survival B Ω * X ≤ 2^12 + 80*(r:ℝ)^2*ρ *
      ((∏ i ∈ J, if Disjoint Ω (B i) then (1/2:ℝ) else 1) *
        ∑ i, if Disjoint Ω (B i) then (0:ℝ) else 1) := by
  let U := univ.filter (fun i => Disjoint Ω (B i))
  let T := univ.filter (fun i => ¬ Disjoint Ω (B i))
  let f (i) := if Disjoint Ω (B i) then (1/2:ℝ) else 1
  have split : U.card + T.card = K := by
    simpa only [card_univ,Fintype.card_fin] using
      (filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => Disjoint Ω (B i)))
  have count : (∑ i, if Disjoint Ω (B i) then (0:ℝ) else 1) = (T.card:ℝ) := by
    unfold T
    rw [← sum_boole]
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
  rw [count]
  have nn (i) : 0 ≤ f i := by unfold f; split <;> norm_num
  have pos : 0 ≤ ∏ i ∈ J, f i := prod_nonneg fun _ _ => nn _
  change _ ≤ 2^12 + _ * ((∏ i ∈ J, f i) * _)
  by_cases few : n ≤ 8*U.card
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have eq : survival B Ω = (1/2:ℝ)^U.card := by
      rw [survival,← prod_filter]
      simp [U]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left area (by positivity)).trans (missed_decay _ few)
  have surv : survival B Ω ≤ ∏ i ∈ J, f i := by
    change (∏ i, f i) ≤ _
    rw [← prod_sdiff (subset_univ J)]
    exact mul_le_of_le_one_left pos
      (prod_le_one (fun i _ => nn i) (fun _ _ => by unfold f; split <;> norm_num))
  have hits : (n:ℝ) ≤ 8*T.card := by exact_mod_cast (show n ≤ 8*T.card by omega)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ (∏ i ∈ J, f i) * (10*ρ*(8*T.card)*(r:ℝ)^2) :=
      mul_le_mul surv (limit.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hits (by positivity)) (by positivity))) hX pos
    _ = _ := by ring

private theorem mean_charge {ι : Type} [Fintype ι] [Nonempty ι]
    (W H G : ι → ℝ) {a X ρ : ℝ} (ha : 1 ≤ a) (hp : 0 < ρ)
    (point : ∀ i, G i * X ≤ 2^12 + 80*(r:ℝ)^2*ρ * (W i * H i))
    (hit : (∑ i, W i * H i) ≤ 8*a/ρ * ∑ i, W i)
    (decay : (∑ i, W i) / Fintype.card ι * (80*(r:ℝ)^2) ≤ 2^50) :
    (∑ i, G i) / Fintype.card ι * X ≤ 2^54 * a := by
  have pos : 0 < (Fintype.card ι:ℝ) := by positivity
  have total := sum_le_sum (s:=univ) fun i _ => point i
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at total
  rw [div_mul_eq_mul_div, sum_mul]
  calc
    _ ≤ (↑(Fintype.card ι)*2^12 + 80*(r:ℝ)^2*ρ * (8*a/ρ * ∑ i, W i)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (total.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hit (by positivity)))) pos.le
    _ = 2^12 + 8*a*((∑ i, W i) / Fintype.card ι * (80*(r:ℝ)^2)) := by
      field_simp
    _ ≤ _ := by linarith only [ha,mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ 8*a)]

open private cap_rate from MatrixCompletion.NAIncoherentJoint in
/-- For each fixed mask, average the success weight over all permutations
of the hidden column supports. -/
theorem narrow_payoff_cost (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ μ)
    (F : IncoherentGeometry n m r μ) (Ω : Sample n m) :
    ((∑ σ, payoff (narrowRect F σ) Ω) / Fintype.card (Equiv.Perm (Fin m))) *
      hiddenRate n m r μ (1/10) ≤ 2^54 * Ω.card := by
  let X := hiddenRate n m r μ (1/10)
  let ρ := min (μ*r) (m:ℝ)
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have up := zero_lt_one.trans_le ha
  have hp : 0 < ρ := by unfold ρ; positivity
  have pos : 0 ≤ X := (hiddenRate_pos rp hrm hmn ha (by norm_num) le_rfl).le
  have capped : X ≤ min ((n:ℝ)*m) (ρ*n*Real.log ((r:ℝ)/(1/10))) :=
    cap_rate hr (by norm_num) le_rfl n m μ
  by_cases e : Ω = ∅
  · simp [e,payoff]
  have one : (1:ℝ) ≤ Ω.card := by
    exact_mod_cast (show 1 ≤ Ω.card from card_pos.mpr (nonempty_iff_ne_empty.mpr e))
  by_cases small : (Ω.card:ℝ) ≤ X / 2^10
  case neg =>
    have bound : (∑ σ, payoff (narrowRect F σ) Ω) / Fintype.card (Equiv.Perm (Fin m)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      refine (sum_le_sum (s:=univ) fun σ _ =>
        (payoff_le_survival (narrowRect F σ) Ω).trans (survival_le_one _ _)).trans_eq ?_
      simp
    exact (mul_le_of_le_one_left pos bound).trans (by linarith only [small,one])
  obtain ⟨J,_,many,space,disj,cheap⟩ := F.flat.cheap_signs hr hrm hmn Ω
  let S i := observed Ω (F.flat.rows i)
  let w := ⌈(m:ℝ)/ρ⌉₊
  have ds : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F.cols i) (F.cols j) :=
    fun i hi j hj ne => F.disj i j (disj i hi j hj ne)
  have lb : (r:ℝ) ≤ ρ :=
    le_min (le_mul_of_one_le_left (by positivity) ha) (by exact_mod_cast hrm)
  have narrow : w ≤ ⌈(m:ℝ)/r⌉₊ := Nat.ceil_mono
    (div_le_div_of_nonneg_left (by positivity) (by positivity) lb)
  have room := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left J.card narrow)).trans space
  have width : (w:ℝ) ≤ 2*m/ρ := by
    have o : 1 ≤ (m:ℝ)/ρ := (one_le_div hp).mpr (min_le_right _ _)
    rw [mul_div_assoc]
    unfold w
    linarith only [o,Nat.ceil_lt_add_one (zero_le_one.trans o)]
  have cost : ∑ i, ((S i).card:ℝ) ≤ Ω.card := by exact_mod_cast F.flat.observed_sum Ω
  have decay := signWeight_decay np mp hr hp (Nat.cast_nonneg Ω.card) J F.cols S ds
    F.width width many room cheap (small.trans (div_le_div_of_nonneg_right capped (by positivity)))
  have hit := signWeight_hits mp J F.cols S ds hp
    (fun i => (Nat.cast_le.mpr (F.width i)).trans width) cost
  have area : X ≤ (n:ℝ)*n := (capped.trans (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (by positivity))
  have lim : X ≤ 10*ρ*n*(r:ℝ)^2 := by
    have log : Real.log ((r:ℝ)/(1/10)) ≤ 10*(r:ℝ)^2 := by
      have h : (1:ℝ) ≤ r := by exact_mod_cast rp
      nlinarith only [h, Real.log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ)/(1/10))]
    refine (capped.trans (min_le_right _ _)).trans ?_
    exact (mul_le_mul_of_nonneg_left log (by positivity)).trans_eq (by ring)
  refine mean_charge (signWeight J F.cols S)
    (fun σ => ∑ i, if Disjoint ((F.cols i).map σ.toEmbedding) (S i) then (0:ℝ) else 1)
    (fun σ => payoff (narrowRect F σ) Ω) one hp ?_ hit decay
  intro σ
  simpa only [payoff, if_neg e, narrowRect, disjoint_observed, S, signWeight] using
    charge pos area hp lim F.flat.many (narrowRect F σ) Ω J

end
end MatrixCompletion.Nonadaptive
