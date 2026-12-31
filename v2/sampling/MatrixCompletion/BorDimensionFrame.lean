import MatrixCompletion.BorDimension

/-! # Recovering frame motion from a projection differential -/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Matrix Module
variable {n r : ℕ} {U A B H J : Mat n r} {I : Fin r → Fin n}

theorem frame_projection_dim (orth : U.transpose * U = 1) :
    finrank ℝ (constrained (U * U.transpose)) ≤ g n r := by
  have symm : (U * U.transpose).transpose = U * U.transpose := by
    rw [transpose_mul,transpose_transpose]
  have idemp : U * U.transpose * (U * U.transpose) = U * U.transpose := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U.transpose,orth,Matrix.one_mul]
  have rankU : (U * U.transpose).rank = r := by
    apply Nat.cast_injective (R:=ℝ)
    rw [rank_trace _ idemp,trace_mul_comm,orth,trace_one,Fintype.card_fin]
  have t := constrained_dim _ symm idemp
  rwa [rankU,Fintype.card_fin] at t

/-- On the identity pivot rows, the derivative of the projection equals
the derivative of the transposed dual. Subtract its contribution and
use duality to recover the moving primal frame. -/
def primal (A : Mat n r) (I : Fin r → Fin n) : Mat n n →ₗ[ℝ] Mat n r where
  toFun Q := (Q - A * Q.submatrix I id) * A
  map_add' := by
    intro X Y
    change (X + Y - A * (X.submatrix I id + Y.submatrix I id)) * A = _
    rw [Matrix.mul_add,add_sub_add_comm,Matrix.add_mul]
  map_smul' := by
    intro c X
    change (c • X - A * (c • X.submatrix I id)) * A = _
    rw [Matrix.mul_smul,← smul_sub,Matrix.smul_mul]
    rfl

theorem primal_eq (ba : B.transpose * A = 1) (ai : A.submatrix I id = 1)
    (hi : H.submatrix I id = 0) :
    primal A I (H * B.transpose + A * J.transpose) = H := by
  have pivot : (H * B.transpose + A * J.transpose).submatrix I id = J.transpose := by
    change H.submatrix I id * B.transpose + A.submatrix I id * J.transpose = _
    rw [hi,ai,Matrix.zero_mul,Matrix.one_mul,zero_add]
  change (H * B.transpose + A * J.transpose -
    A * (H * B.transpose + A * J.transpose).submatrix I id) * A = H
  rw [pivot,add_sub_cancel_right,Matrix.mul_assoc,ba,Matrix.mul_one]

end
end MatrixCompletion.Nonadaptive.BorDimension
