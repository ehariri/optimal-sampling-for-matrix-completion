import MatrixCompletion.BorDimensionFrame
import MatrixCompletion.BorMotion

/-! # Dimension of the chart motions at a fixed score profile -/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Matrix Module SampleReuse
variable {n m r : ℕ}

private def chartMap (P : Mat n n) (L : Mat m m) (I : Fin r → Fin n) (K : Fin r → Fin m)
    (A : Mat n r) (U : Mat m r) (C : Mat r r) :
    Mat r r × constrained P × constrained L →ₗ[ℝ] Mat n m where
  toFun z := primal A I z.2.1.val * C * U.transpose + A * z.1 * U.transpose +
    A * C * (primal U K z.2.2.val).transpose
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,
      Matrix.add_mul,Matrix.mul_add,transpose_add]
    abel
  map_smul' := by
    intro c x
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,map_smul,
      Matrix.smul_mul,Matrix.mul_smul,transpose_smul,smul_add]
    rfl

/-- A common subspace of the matrix tangent space contains every motion
obeying the two sets of linearized projection and pivot equations.
Its dimension is bounded by the core size plus both score contributions. -/
theorem directions_exist {M : Mat n m} (S : CompactSVD M r)
    (I : Fin r → Fin n) (K : Fin r → Fin m) (A B : Mat n r) (U V : Mat m r) (C : Mat r r)
    (ab : A * B.transpose = S.U * S.U.transpose) (uv : U * V.transpose = S.V * S.V.transpose)
    (ba : B.transpose * A = 1) (vu : V.transpose * U = 1)
    (ai : A.submatrix I id = 1) (uk : U.submatrix K id = 1) :
    ∃ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S ∧
      finrank ℝ W ≤ r*r+(r-1)*((n-r-1)+(m-r-1)) ∧
      ∀ (H J : Mat n r) (T Z : Mat m r) (D : Mat r r),
        H.submatrix I id = 0 → T.submatrix K id = 0 →
        H * B.transpose + A * J.transpose ∈ constrained (S.U * S.U.transpose) →
        T * V.transpose + U * Z.transpose ∈ constrained (S.V * S.V.transpose) →
        H * C * U.transpose + A * D * U.transpose + A * C * T.transpose ∈ W := by
  let f := chartMap (S.U * S.U.transpose) (S.V * S.V.transpose) I K A U C
  refine ⟨LinearMap.range f,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact motion_tangent S C z.1 (primal A I z.2.1.val) (primal U K z.2.2.val) ba vu ab uv
  · apply le_trans (LinearMap.finrank_range_le f)
    rw [finrank_prod,finrank_prod,finrank_matrix,finrank_self,mul_one,Fintype.card_fin,Nat.mul_add]
    exact Nat.add_le_add_left
      (Nat.add_le_add (frame_projection_dim S.orthU) (frame_projection_dim S.orthV)) _
  · intro H J T Z D hi tk left right
    refine ⟨(D,⟨_,left⟩,⟨_,right⟩),?_⟩
    change primal A I (H * B.transpose + A * J.transpose) * C * U.transpose +
      A * D * U.transpose +
      A * C * (primal U K (T * V.transpose + U * Z.transpose)).transpose = _
    rw [primal_eq ba ai hi,primal_eq vu uk tk]

end
end MatrixCompletion.Nonadaptive.BorDimension
