import MatrixCompletion.NAModel
import MatrixCompletion.LevIID
import MatrixCompletion.SamplingPoisson

/-! # Independent entry masks with arbitrary inclusion probabilities

We use joint avoidance probabilities as the common language for independent
masks and the range of a sequence of weighted draws with a Poisson length.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m : ℕ}

/-- The product law of the entry indicators, including probabilities zero and one. -/
def bern (p : Entry n m → ℝ) : Weight n m := fun Ω =>
  (∏ e ∈ Ω, p e) * ∏ e ∈ Ωᶜ, (1 - p e)

theorem bern_total (p : Entry n m → ℝ) : ∑ Ω, bern p Ω = 1 := by
  simpa [bern,add_sub_cancel] using (Fintype.prod_add p (fun e => 1 - p e)).symm

theorem bern_law (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (hp' : ∀ e, p e ≤ 1) :
    IsLaw (bern p) :=
  ⟨fun _ => mul_nonneg (prod_nonneg fun e _ => hp e)
    (prod_nonneg fun e _ => sub_nonneg.mpr (hp' e)), bern_total p⟩

theorem bern_miss (p : Entry n m → ℝ) (B : Sample n m) :
    chance (bern p) (fun Ω => Disjoint Ω B) = ∏ e ∈ B, (1 - p e) := by
  let f (e : Entry n m) := if e ∈ B then 0 else p e
  have one (e : Entry n m) : f e + (1 - p e) = if e ∈ B then 1 - p e else 1 := by
    by_cases h : e ∈ B <;> simp [f,h]
  have expand := Fintype.prod_add f (fun e => 1 - p e)
  simp_rw [one] at expand
  rw [Fintype.prod_ite_mem] at expand
  rw [expand]
  unfold chance
  apply sum_congr rfl
  intro Ω _
  by_cases h : Disjoint Ω B
  · rw [if_pos h]
    have same : ∏ e ∈ Ω, f e = ∏ e ∈ Ω, p e :=
      prod_congr rfl fun e he => if_neg (disjoint_left.mp h he)
    rw [same]; rfl
  · rw [if_neg h]
    rw [disjoint_left] at h
    push_neg at h
    obtain ⟨e,he,hB⟩ := h
    rw [prod_eq_zero he (show f e = 0 from if_pos hB),zero_mul]

theorem bern_independent (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (hp' : ∀ e, p e ≤ 1) :
    Independent (bern p) :=
  ⟨fun e => 1 - p e, fun e => sub_nonneg.mpr (hp' e),
    fun e => sub_le_self _ (hp e), bern_miss p⟩

theorem Independent.disjoint_miss {w : Weight n m} (hw : Independent w)
    (A B : Sample n m) (h : Disjoint A B) :
    chance w (fun Ω => Disjoint Ω A ∧ Disjoint Ω B) =
      chance w (fun Ω => Disjoint Ω A) * chance w (fun Ω => Disjoint Ω B) := by
  obtain ⟨q,_,_,law⟩ := hw
  simp_rw [← disjoint_union_right]
  rw [law,law,law,prod_union h]

private theorem expected_card {w : Weight n m} (hw : ∑ Ω, w Ω = 1) (q : Entry n m → ℝ)
    (h : ∀ B : Sample n m, chance w (fun Ω => Disjoint Ω B) = ∏ e ∈ B, q e) :
    cost w = ∑ e, (1 - q e) := by
  have one (e : Entry n m) :
      (∑ Ω, if e ∈ Ω then w Ω else 0) = 1 - q e := by
    have miss : (∑ Ω : Sample n m, if e ∉ Ω then w Ω else 0) = q e := by
      simpa [chance] using h {e}
    rw [← miss, ← hw, ← sum_sub_distrib]
    apply sum_congr rfl
    intro Ω _
    by_cases he : e ∈ Ω <;> simp [he]
  simp_rw [← one]
  rw [sum_comm]
  unfold cost
  apply sum_congr rfl
  intro Ω _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem independent_cost {w : Weight n m} (hw : IsLaw w) (q : Entry n m → ℝ)
    (h : ∀ B : Sample n m, chance w (fun Ω => Disjoint Ω B) = ∏ e ∈ B, q e) :
    cost w = ∑ e, (1 - q e) := expected_card hw.2 q h

theorem bern_cost (p : Entry n m → ℝ) : cost (bern p) = ∑ e, p e := by
  simpa only [sub_sub_cancel] using expected_card (bern_total p) (fun e => 1 - p e) (bern_miss p)

end
end MatrixCompletion.Nonadaptive
