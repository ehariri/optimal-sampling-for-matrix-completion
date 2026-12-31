import MatrixCompletion.BorGauge
import MatrixCompletion.BorEnumCoord
import MatrixCompletion.BorColor
import MatrixCompletion.BorMotion

/-! # Coordinate charts that respect projection components -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

open BorCoord BorDimension

/-- Normalize pivots to the identity. The component labels ensure
that differentiating does not open a new projection block. -/
theorem gauge_labels {Y : Mat n r} (g : BorGauge Y) :
    ∃ a : Fin n → Fin (r+1),
      SideOK g.I a (fun i => ∑ j, (Y i j)^2) g.A g.B ∧
      ∀ H J : Mat n r, SideKer g.I a g.A g.B H J →
        H*g.B.transpose+g.A*J.transpose ∈ constrained (Y*Y.transpose) := by
  obtain ⟨a,ha,hq⟩ := coloring Y
  refine ⟨a,⟨g.pivot,g.dual,?_,?_,?_⟩,?_⟩
  · rw [g.proj, Matrix.transpose_mul,Matrix.transpose_transpose]
  · intro i
    rw [g.proj]
    simp [Matrix.mul_apply,pow_two]
  · rw [g.proj]
    exact ha
  · intro H J ker
    refine ⟨⟨ker.symm,?_⟩,ker.diag,hq _ ker.block⟩
    rw [← g.proj]
    exact gauge_tangent g.dual ker.gram

theorem gauge_dual_zero {Y : Mat n r} (g : BorGauge Y) {J : Mat n r}
    (h : J.transpose * g.A = 0)
    (s : (g.A * J.transpose).transpose = g.A * J.transpose) : J = 0 := by
  let Q := g.A * J.transpose
  have unit : Q.transpose * Q = 0 := by
    rw [show Q.transpose = Q from s]
    unfold Q
    rw [← Matrix.mul_assoc,Matrix.mul_assoc g.A J.transpose g.A,h,
      Matrix.mul_zero,Matrix.zero_mul]
  have q : Q = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa using unit)
  exact (gauge_inj (H := 0) g.pivot g.dual rfl
    (by rw [Matrix.zero_mul,zero_add]; exact q)).2

theorem gauge_pair_zero {Y : Mat n r} (g : BorGauge Y) {a : Fin n → Fin (r+1)}
    {H J : Mat n r} (ker : SideKer g.I a g.A g.B H J) (hz : H = 0) : J = 0 := by
  apply gauge_dual_zero g
  · simpa [hz] using ker.gram
  · simpa only [hz,Matrix.zero_mul,zero_add] using ker.symm

end
end MatrixCompletion.Nonadaptive
