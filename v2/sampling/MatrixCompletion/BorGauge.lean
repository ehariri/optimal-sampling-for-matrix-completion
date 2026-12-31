import MatrixCompletion.BorUniqueCross

/-! # A polynomial chart for a frame and its dual

Choose independent rows and normalize them to the identity. The dual
factor keeps the original orthogonal projection.
-/

namespace MatrixCompletion.Nonadaptive
open Matrix Module
variable {n m r : ℕ}

structure BorGauge (U : Mat n r) where
  I : Fin r ↪ Fin n
  A : Mat n r
  B : Mat n r
  T : Mat r r
  pivot : A.submatrix I id = 1
  dual : B.transpose * A = 1
  proj : A * B.transpose = U * U.transpose
  basis : A*T = U
  unit : IsUnit T

open private basis_rows from MatrixCompletion.BorUniqueCross in
/-- The gauge exists even if the original score vector has zero entries. -/
theorem bor_gauge (U : Mat n r) (gram : U.transpose * U = 1) :
    Nonempty (BorGauge U) := by
  obtain ⟨I,span⟩ := basis_rows U gram
  let T : Mat r r := U.submatrix I id
  have unit : IsUnit T := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit,linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin r) = Set.finrank ℝ (Set.range (fun i => U (I i)))
    rw [Set.finrank,span,finrank_top,finrank_pi]
  have det := (Matrix.isUnit_iff_isUnit_det T).mp unit
  refine ⟨⟨I,U*T⁻¹,U*T.transpose,T,?_,?_,?_,?_,unit⟩⟩
  · rw [submatrix_mul _ _ _ id _ Function.bijective_id]
    exact T.mul_nonsing_inv det
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc T,← Matrix.mul_assoc U.transpose,
      gram,Matrix.one_mul,T.mul_nonsing_inv det]
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc U,
      ← Matrix.mul_assoc T⁻¹,T.nonsing_inv_mul det,Matrix.one_mul]
  · rw [Matrix.mul_assoc,T.nonsing_inv_mul det,Matrix.mul_one]

/-- The reconstructed core remains nonsingular after the two basis changes. -/
theorem gauge_core {X : Mat n m} (S : CompactSVD X r) (g : BorGauge S.U) (h : BorGauge S.V) :
    ∃ C : Mat r r, IsUnit C ∧ X = g.A*C*h.A.transpose := by
  have det : IsUnit (diagonal S.σ) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (S.positive i).ne'
  refine ⟨g.T * diagonal S.σ * h.T.transpose,
    (g.unit.mul det).mul ((isUnit_transpose _).mpr h.unit),?_⟩
  calc
    X = (g.A*g.T)*diagonal S.σ*(h.A*h.T).transpose := by rw [g.basis,h.basis]; exact S.reconstruct
    _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]

variable {A B H J : Mat n r}

/-- Differentiating the duality relation enforces the projection identity. -/
theorem gauge_tangent (dual : B.transpose * A = 1)
    (der : J.transpose * A + B.transpose * H = 0) :
    let P := A*B.transpose
    let Q := H*B.transpose + A*J.transpose
    P*Q + Q*P = Q := by
  have van : A * (J.transpose * A + B.transpose * H) * B.transpose = 0 := by
    rw [der,Matrix.mul_zero,Matrix.zero_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at van
  dsimp only
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc A B.transpose (A*J.transpose),
    ← Matrix.mul_assoc B.transpose A J.transpose, dual, Matrix.one_mul,
    Matrix.mul_assoc H B.transpose (A*B.transpose),← Matrix.mul_assoc B.transpose A B.transpose,
    dual, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [eq_neg_of_add_eq_zero_left van]
  abel

/-- Restricting the differentiated projection to the pivot rows first
recovers the dual variation and then recovers the primal variation. -/
theorem gauge_inj {I : Fin r ↪ Fin n} (pivot : A.submatrix I id = 1)
    (dual : B.transpose * A = 1) (dh : H.submatrix I id = 0)
    (zero : H*B.transpose + A*J.transpose = 0) : H = 0 ∧ J = 0 := by
  have sub := congrArg (fun Z : Mat n n => Z.submatrix I id) zero
  change (H*B.transpose).submatrix I id + (A*J.transpose).submatrix I id = 0 at sub
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul A _ _ id _ Function.bijective_id,dh,pivot,Matrix.zero_mul,Matrix.one_mul,
    zero_add] at sub
  have hj : J = 0 := transpose_eq_zero.mp sub
  rw [hj,transpose_zero,Matrix.mul_zero,add_zero] at zero
  refine ⟨?_,hj⟩
  calc
    H = (H*B.transpose)*A := by rw [Matrix.mul_assoc,dual,Matrix.mul_one]
    _ = 0 := by rw [zero,Matrix.zero_mul]

end MatrixCompletion.Nonadaptive
