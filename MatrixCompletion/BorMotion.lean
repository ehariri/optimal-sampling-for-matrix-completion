import MatrixCompletion.Foundations

/-! # Linearization of two graph frames and an invertible core

Each summand of the differential lies in the rank-r tangent space.
At the chosen identity minors, the differential reveals first the motion
of the core and then the two frame motions.
-/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Matrix SampleReuse

variable {n m r : ℕ} {X : Mat n m} {A B H : Mat n r} {U V T : Mat m r}
    {C D : Mat r r} {I : Fin r → Fin n} {K : Fin r → Fin m}

/-- Differentiating a two-frame factorization produces a tangent vector. -/
theorem motion_tangent (S : CompactSVD X r) (C D : Mat r r) (H : Mat n r) (T : Mat m r)
    (hA : B.transpose * A = 1) (hU : V.transpose * U = 1)
    (hP : A * B.transpose = S.U * S.U.transpose)
    (hL : U * V.transpose = S.V * S.V.transpose) :
    H*C*U.transpose + A*D*U.transpose + A*C*T.transpose ∈ tangentSpace S := by
  have hleft : (1 - S.U * S.U.transpose) * A = 0 := by
    rw [← hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hA, Matrix.mul_one, sub_self]
  have hright : U.transpose * (1 - S.V * S.V.transpose) = 0 := by
    have h : (1 - S.V * S.V.transpose) * U = 0 := by
      rw [← hL, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
    simpa only [transpose_mul,transpose_sub,transpose_one,transpose_transpose,transpose_zero]
      using congrArg Matrix.transpose h
  have htan (Z : Mat n m) (hz : (1 - S.U * S.U.transpose) * Z *
      (1 - S.V * S.V.transpose) = 0) : Z ∈ tangentSpace S := by
    rw [← Recht.tangentPerp_factor] at hz
    exact (sub_eq_zero.mp hz).symm
  apply htan
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hleft, Matrix.zero_mul,
    add_zero]
  rw [Matrix.mul_assoc, hright, Matrix.mul_zero]

private theorem sub_product {a b : ℕ} (A : Mat n r) (C : Mat r r) (U : Mat m r)
    (i : Fin a → Fin n) (j : Fin b → Fin m) :
    (A * C * U.transpose).submatrix i j =
      A.submatrix i id * C * (U.submatrix j id).transpose := rfl

/-- A vanishing matrix motion forces all three factors to be stationary
when the chosen pivot rows of each frame are held fixed. -/
theorem motion_zero (hA : A.submatrix I id = 1) (hU : U.submatrix K id = 1)
    (hH : H.submatrix I id = 0) (hT : T.submatrix K id = 0) (hC : IsUnit C)
    (hz : H*C*U.transpose + A*D*U.transpose + A*C*T.transpose = 0) :
    H = 0 ∧ T = 0 ∧ D = 0 := by
  have sub {a b : ℕ} (i : Fin a → Fin n) (j : Fin b → Fin m) :
      H.submatrix i id * C * (U.submatrix j id).transpose +
      A.submatrix i id * D * (U.submatrix j id).transpose +
      A.submatrix i id * C * (T.submatrix j id).transpose = 0 := by
    simp only [← sub_product]
    exact congrArg (fun Y : Mat n m => Y.submatrix i j) hz
  have hd : D = 0 := by simpa [hA,hU,hH,hT] using sub I K
  have hh : H*C = 0 := by simpa [hU,hT,hd] using sub id K
  have ht : C*T.transpose = 0 := by simpa [hA,hH,hd] using sub I id
  have hu := (Matrix.isUnit_iff_isUnit_det C).mp hC
  refine ⟨?_,?_,hd⟩
  · simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv C hu,Matrix.mul_one,Matrix.zero_mul]
      using congrArg (fun Z : Mat n r => Z * C⁻¹) hh
  · have eq : T.transpose = 0 := by
      simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul C hu,Matrix.one_mul,Matrix.mul_zero]
        using congrArg (fun Z : Mat r m => C⁻¹ * Z) ht
    simpa using congrArg Matrix.transpose eq

end
end MatrixCompletion.Nonadaptive.BorDimension
