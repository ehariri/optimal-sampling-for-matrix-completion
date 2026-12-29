import MatrixCompletion.GridSquare

/-! # The full square-grid lower bound

A shift avoiding the finitely many characteristic roots preserves every
independent grid coordinate. The resulting square matrices are invertible.
Their singular bases span the same coordinate subspaces after padding.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Matrix

variable {n m r d : ℕ} {c : ℝ}

namespace Grid

private theorem shift_invertible {ι : Type} [Fintype ι] (A : ι → Mat r r) :
    ∃ t : ℝ, ∀ i, IsUnit (Matrix.scalar (Fin r) t - A i) := by
  let bad (i : ι) := (A i).charpoly.roots.toFinset
  obtain ⟨t,ht⟩ := (univ.biUnion bad).exists_notMem
  refine ⟨t,fun i => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.eval_charpoly, isUnit_iff_ne_zero]
  intro h
  apply ht
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  exact Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (A i).charpoly_monic.ne_zero).mpr (Polynomial.IsRoot.def.mpr h))

/-- The right singular basis diagonalizes the positive definite Gram matrix.
Normalize the resulting columns to get the left singular basis. -/
private theorem invertible_svd (A : Mat r r) (ha : IsUnit A) :
    Nonempty (CompactSVD A r) := by
  have g : (A.transpose * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit ha)
  let V : Mat r r := g.isHermitian.eigenvectorUnitary.val
  let evs := g.isHermitian.eigenvalues
  have vp (i) : 0 < evs i := g.eigenvalues_pos i
  have gv : V.transpose * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using g.isHermitian.eigenvectorUnitary.property.1
  have gv' : V * V.transpose = 1 := Matrix.mul_eq_one_comm.mp gv
  have ev : A.transpose * A = V * Matrix.diagonal evs * V.transpose := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using g.isHermitian.spectral_theorem
  have gram : (A*V).transpose * (A*V) = Matrix.diagonal evs := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose,ev,
      Matrix.mul_assoc (V * Matrix.diagonal evs),gv,Matrix.mul_one,
      ← Matrix.mul_assoc,gv,Matrix.one_mul]
  let s i := √(evs i)
  have sp (i) : 0 < s i := Real.sqrt_pos.mpr (vp i)
  let D := Matrix.diagonal (fun i => (s i)⁻¹)
  have inv : D * Matrix.diagonal s = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp [fun i => (sp i).ne']
  have dd : Matrix.diagonal evs = Matrix.diagonal s * Matrix.diagonal s := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => (Real.mul_self_sqrt (vp i).le).symm)
  refine ⟨A * V * D, V, s, ?_, gv, sp, ?_⟩
  · have sym : D.transpose = D := Matrix.diagonal_transpose _
    rw [Matrix.transpose_mul,sym,Matrix.mul_assoc,← Matrix.mul_assoc (A*V).transpose,
      gram,dd,Matrix.mul_assoc (Matrix.diagonal s),Matrix.mul_eq_one_comm.mp inv,
      Matrix.mul_one,inv]
  · rw [Matrix.mul_assoc (A*V) D,inv,Matrix.mul_one,Matrix.mul_assoc,gv',Matrix.mul_one]

open private pad_score pad_gram from MatrixCompletion.GridSquare in
theorem full_core (hrm : r ≤ m) (hmn : m ≤ n) (hc : 0 < c)
    (bound : ProjectionBound n m r d c) : r*r ≤ d := by
  refine projection_grid_two hc bound ?_
  intro B hb
  have hrn := hrm.trans hmn
  let H (x : Fin r → Fin r → Fin B) : Mat r r := fun i j => (x i j).val
  obtain ⟨t,hunit⟩ := shift_invertible H
  let M (x : Fin r → Fin r → Fin B) := Matrix.scalar (Fin r) t - H x
  let X (x : Fin r → Fin r → Fin B) := coord hrn * M x * (coord hrm).transpose
  let z : Scores n m := (fun i => ∑ j, (coord hrn i j)^2, fun i => ∑ j, (coord hrm i j)^2)
  have inj : Function.Injective X := by
    intro x y h
    funext i j
    apply Fin.ext
    have eq : M x i j = M y i j := by
      simpa only [X,coord_right,coord_left] using
        congrFun (congrFun h (Fin.castLE hrn i)) (Fin.castLE hrm j)
    simpa only [M,H,Matrix.sub_apply,sub_right_inj,Nat.cast_inj] using eq
  refine ⟨z,univ.image X,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨x,_,rfl⟩ := mem_image.mp hY
    obtain ⟨D⟩ := invertible_svd (M x) (hunit x)
    have recn : X x = coord hrn * D.U * Matrix.diagonal D.σ *
        (coord hrm * D.V).transpose := by
      unfold X
      conv_lhs => rw [D.reconstruct]
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    let S : CompactSVD (X x) r :=
      ⟨coord hrn * D.U,coord hrm * D.V,D.σ,pad_gram hrn D.U D.orthU,
        pad_gram hrm D.V D.orthV,D.positive,recn⟩
    exact ⟨S,Prod.ext (funext (pad_score hrn D.U (Matrix.mul_eq_one_comm.mp D.orthU)))
      (funext (pad_score hrm D.V (Matrix.mul_eq_one_comm.mp D.orthV)))⟩
  · simp [card_image_of_injective _ inj,pow_mul]
  · intro e
    rw [image_image]
    have each (i j) : (univ.image (fun x => M x i j)).card ≤ B := by
      refine range_bound _ (fun k : Fin B => Matrix.scalar (Fin r) t i j - (k.val:ℝ)) ?_
      exact fun x => ⟨x i j,rfl⟩
    exact (right_count hrm _ hb (left_count hrn M hb each) e.1 e.2).trans (by omega)

end Grid

/-- Independent variation of every entry of an invertible square core forces
at least r² observations, even with the exact leverage scores. -/
theorem projection_floor_square (hrm : r ≤ m) (hmn : m ≤ n) (hc : 0 < c)
    (bound : ProjectionBound n m r d c) : r*r ≤ d :=
  Grid.full_core hrm hmn hc bound

end
end MatrixCompletion.Nonadaptive
