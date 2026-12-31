import MatrixCompletion.NAUniformCross

/-! # Sampling whole rows and columns with leverage overestimates

Each supplied vector is normalized by its own mass. The resulting sampling
probabilities dominate the true scores divided by αr on both axes.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Leverage

private theorem normalized_scores {n r : ℕ} {α : ℝ}
    (U : Mat n r) (gram : U.transpose * U = 1) (hr : 0 < r)
    (u : Fin n → ℝ) (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ α*r) :
    let p := fun i => u i / ∑ j, u j
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ∀ i, lev U i ≤ α*r*p i := by
  have mass : 0 < ∑ i, u i := calc
    0 < (r:ℝ) := by exact_mod_cast hr
    _ = ∑ i, lev U i := (sum_lev U gram).symm
    _ ≤ ∑ i, u i := sum_le_sum fun i _ => hu i
  have nonneg (i) : 0 ≤ u i / ∑ j, u j :=
    div_nonneg ((lev_nonneg U i).trans (hu i)) mass.le
  refine ⟨nonneg,?_,?_⟩
  · rw [← sum_div, div_self mass.ne']
  · intro i
    have le := mul_le_mul_of_nonneg_right su (nonneg i)
    rw [mul_div_cancel₀ _ mass.ne'] at le
    exact (hu i).trans le

open private uniform_cross_budget from MatrixCompletion.NAUniformCross in
/-- An explicit nonadaptive law from score upper bounds. The support bound
holds for every outcome, and the same rank decoder works for every target. -/
theorem approximate_joint_upper {n m r : ℕ} {α δ : ℝ} {X : Mat n m}
    (S : CompactSVD X r) (hr : 0 < r) (tall : m ≤ n) (ha : 1 ≤ α)
    (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : ∀ i, (scores S).1 i ≤ u i) (hv : ∀ j, (scores S).2 j ≤ v j)
    (su : ∑ i, u i ≤ α*r) (sv : ∑ j, v j ≤ α*r)
    (hp : 0 < δ) (hd : δ ≤ 1/10) :
    let p := fun i => u i / ∑ j, u j
    let q := fun j => v j / ∑ i, v i
    let t := ⌈α*r * Real.log (2*r/δ)⌉₊
    let w := crossLaw p q t
    IsLaw w ∧
      (∀ Ω, w Ω ≠ 0 → (Ω.card : ℝ) ≤ 32 * min (↑(n*m) : ℝ)
        (α * ↑(r*n) * Real.log ((r:ℝ)/δ))) ∧
      1-δ ≤ chance w (fun Ω => SameRankUnique r Ω X) ∧
      maskRisk w (rankDecoder n m r) X ≤ δ := by
  let t := ⌈α*r * Real.log (2*r/δ)⌉₊
  obtain ⟨pu,tu,domU⟩ := normalized_scores S.U S.orthU hr u hu su
  obtain ⟨pv,tv,domV⟩ := normalized_scores S.V S.orthV hr v hv sv
  have hR : 1 ≤ α*r := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hr)
  have law := cross_law pu tu pv tv t
  have good := cross_success S pu tu pv tv hR domU domV hr hp (by linarith only [hd])
    (Nat.le_ceil (α*r * Real.log (2*r/δ)))
  refine ⟨law,?_,good,(rankDecoder_risk law S).trans (sub_le_comm.mp good)⟩
  intro Ω hΩ
  exact (Nat.cast_le.mpr (cross_size hΩ)).trans (uniform_cross_budget hr tall ha hp hd)

end MatrixCompletion.Nonadaptive
