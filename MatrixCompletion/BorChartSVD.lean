import MatrixCompletion.GridCore

/-! # Singular values and leverage scores on a full-rank chart

The two Gram inverses describe the score maps directly, without any
continuous choice of singular bases.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Matrix Leverage Grid

private theorem chart_basis {n r : ℕ} (Z : Mat n r) (hZ : IsUnit (Z.transpose * Z)) :
    ∃ (U : Mat n r) (L : Mat r r), IsUnit L ∧ U.transpose * U = 1 ∧ Z = U * L ∧
      U * U.transpose = Z * (Z.transpose * Z)⁻¹ * Z.transpose := by
  have inj : Function.Injective Z.mulVec := by
    intro x y eq
    apply Matrix.mulVec_injective_of_isUnit hZ
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,eq]
  have g : (Z.transpose * Z).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Z inj
  let Q : Mat r r := g.isHermitian.eigenvectorUnitary.val
  let v := g.isHermitian.eigenvalues
  have ev : Z.transpose * Z = Q * Matrix.diagonal v * Q.transpose := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using g.isHermitian.spectral_theorem
  let D := Matrix.diagonal (fun i => √(v i))
  have dd : D * D = Matrix.diagonal v := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => Real.mul_self_sqrt (g.eigenvalues_pos i).le)
  let L := D * Q.transpose
  have factor : Z.transpose * Z = L.transpose * L := by
    have dt : D.transpose = D := Matrix.diagonal_transpose _
    unfold L
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, dt,
      ← Matrix.mul_assoc,Matrix.mul_assoc Q D D,dd,ev]
  have det : IsUnit L.det := by
    rw [factor, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hZ
    exact isUnit_of_mul_isUnit_right hZ
  have inv := L.nonsing_inv_mul det
  have it : L⁻¹.transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, L.mul_nonsing_inv det, Matrix.transpose_one]
  refine ⟨Z * L⁻¹,L,(Matrix.isUnit_iff_isUnit_det _).mpr det,?_,?_,?_⟩
  · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Z.transpose,
      factor,Matrix.mul_assoc L.transpose, L.mul_nonsing_inv det, Matrix.mul_one,it]
  · rw [Matrix.mul_assoc,inv,Matrix.mul_one]
  · rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,factor,Matrix.mul_inv_rev L.transpose L]
    simp only [Matrix.mul_assoc]

private theorem chart_rotate {n r : ℕ} (U : Mat n r) (Q : Mat r r)
    (hq : Q.transpose * Q = 1) (i : Fin n) :
    ∑ j, ((U * Q) i j)^2 = (U * U.transpose) i i := by
  have eq : U * Q * (U * Q).transpose = U * U.transpose := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      Matrix.mul_eq_one_comm.mp hq, Matrix.one_mul]
  rw [← eq]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]

open private invertible_svd from MatrixCompletion.GridCore in
theorem chart_svd {n m r : ℕ} (Z : Mat n r) (W : Mat m r) (C : Mat r r)
    (hZ : IsUnit (Z.transpose * Z)) (hW : IsUnit (W.transpose * W)) (hC : IsUnit C) :
    ∃ S : CompactSVD (Z*C*W.transpose) r, Leverage.scores S =
      (fun i => (Z * (Z.transpose * Z)⁻¹ * Z.transpose) i i,
        fun j => (W * (W.transpose * W)⁻¹ * W.transpose) j j) := by
  obtain ⟨U,L,hl,hu,hz,pu⟩ := chart_basis Z hZ
  obtain ⟨V,R,hr,hv,hw,pv⟩ := chart_basis W hW
  obtain ⟨S⟩ := invertible_svd (L*C*R.transpose)
    ((hl.mul hC).mul ((Matrix.isUnit_transpose R).mpr hr))
  have recn : Z*C*W.transpose = (U*S.U) * Matrix.diagonal S.σ * (V*S.V).transpose := by
    calc
      _ = U * (L*C*R.transpose) * V.transpose := by
        rw [hz,hw,Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        conv_lhs => rw [S.reconstruct]
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  have gu : (U*S.U).transpose * (U*S.U) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose,
      hu, Matrix.one_mul,S.orthU]
  have gv : (V*S.V).transpose * (V*S.V) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.transpose,
      hv, Matrix.one_mul,S.orthV]
  refine ⟨⟨U*S.U,V*S.V,S.σ,gu,gv,S.positive,recn⟩,?_⟩
  rw [← pu,← pv]
  exact Prod.ext (funext (chart_rotate U S.U S.orthU)) (funext (chart_rotate V S.V S.orthV))

end
end MatrixCompletion.Nonadaptive
