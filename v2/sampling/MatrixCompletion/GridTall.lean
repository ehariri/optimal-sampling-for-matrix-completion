import MatrixCompletion.GridCode
import MatrixCompletion.GridPad

/-! # Tall grids with fixed leverage scores

Choose a large class of integer arrays with common Gram matrix and row
norms. Appending one shared block of r rows makes the columns orthogonal
with equal norms. Scaling therefore yields a compact singular value
decomposition without mixing the grid coordinates.
-/

namespace MatrixCompletion.Nonadaptive.Grid
noncomputable section
open Finset Classical Leverage Matrix

variable {n m r h B d : ℕ} {c : ℝ}

private def join (e : (Fin h ⊕ Fin r) ≃ Fin n) (C : Mat r r) (x : Arr h r B) :
    Mat n r := fun i => Sum.elim (raw x) C (e.symm i)

private theorem join_gram (e : (Fin h ⊕ Fin r) ≃ Fin n) (C : Mat r r) (x : Arr h r B) :
    (join e C x).transpose * join e C x = (raw x).transpose * raw x + C.transpose * C := by
  ext i j
  let P := Sum.elim (raw x) C
  change (∑ k, P (e.symm k) i * P (e.symm k) j) = _
  rw [e.symm.sum_comp (fun k => P k i * P k j), Fintype.sum_sum_type]
  rfl

private theorem join_inj (e : (Fin h ⊕ Fin r) ≃ Fin n) (C : Mat r r) (hm : r ≤ m) :
    Function.Injective (fun x : Arr h r B => join e C x * (coord hm).transpose) := by
  intro x y eq
  funext i j
  apply Fin.ext
  have val := congrFun (congrFun eq (e (.inl i))) (Fin.castLE hm j)
  simp only [coord_right] at val
  simpa [join,raw] using val

private theorem join_count (e : (Fin h ⊕ Fin r) ≃ Fin n) (C : Mat r r) (hb : 0 < B) :
    ∀ i j, (univ.image (fun x : Arr h r B => join e C x i j)).card ≤ B := by
  intro i j
  cases eq : e.symm i with
  | inl k =>
    refine range_bound _ (fun u : Fin B => (u.val:ℝ)) fun x => ⟨x k j,?_⟩
    simp [join,eq,raw]
  | inr k =>
    exact constant_bound hb _ (C k j) fun x => by simp [join,eq]

private def normalize (t : ℝ) (Y : Mat n r) : Mat n r := (√t)⁻¹ • Y

private theorem norm_gram {t : ℝ} (tp : 0 < t) (Y : Mat n r)
    (gram : Y.transpose * Y = t • (1 : Mat r r)) :
    (normalize t Y).transpose * normalize t Y = 1 := by
  unfold normalize
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,gram,
    smul_smul, ← pow_two, inv_pow,Real.sq_sqrt tp.le,smul_smul,inv_mul_cancel₀ tp.ne',one_smul]

private theorem norm_reconstruct {t : ℝ} (tp : 0 < t) (Y : Mat n r) :
    normalize t Y * Matrix.diagonal (fun _ => √t) = Y := by
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [normalize,Matrix.smul_apply,smul_eq_mul]
  have pos := Real.sqrt_pos.mpr tp
  field_simp

private theorem join_scores {t : ℝ} (e : (Fin h ⊕ Fin r) ≃ Fin n) (C : Mat r r)
    {x a : Arr h r B} (norm : ∀ i, (∑ j, (raw x i j)^2) = ∑ j, (raw a i j)^2)
    (i : Fin n) :
    (∑ j, (normalize t (join e C x) i j)^2) = ∑ j, (normalize t (join e C a) i j)^2 := by
  simp only [normalize, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  cases eq : e.symm i with
  | inl k => simp [join,eq,norm]
  | inr k => simp [join,eq]

/-- An h by r array supplies hr parameters. The code for its row norms
and upper triangular Gram data consumes at most 2(h+r(r+1)/2) powers of the grid size. -/
theorem tall (hrm : r ≤ m) (eq : h+r=n) (hc : 0 < c)
    (bound : ProjectionBound n m r d c) :
    r*h ≤ 2*(Fintype.card (Upper r)+h) + d := by
  let e : (Fin h ⊕ Fin r) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [eq])
  refine projection_grid_loss (C := (h+r+1)^(Fintype.card (Upper r)+h)) hc bound ?_
  intro B hb
  obtain ⟨a,F,size,gram,norm⟩ := fiber h r hb
  have sym : ((raw a).transpose * raw a).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self (raw a)
  obtain ⟨t,C,tp,fill⟩ := complete _ sym
  let X (x : Arr h r B) := join e C x * (coord hrm).transpose
  let z : Scores n m :=
    (fun i => ∑ j, (normalize t (join e C a) i j)^2, fun i => ∑ j, (coord hrm i j)^2)
  refine ⟨z,F.image X,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    have g : (join e C x).transpose * join e C x = t • (1 : Mat r r) := by
      rw [join_gram,gram x hx,fill]
    let S : CompactSVD (X x) r :=
      ⟨normalize t (join e C x),coord hrm,fun _ => √t,norm_gram tp _ g,
        coord_gram hrm,fun _ => Real.sqrt_pos.mpr tp,by rw [norm_reconstruct tp]⟩
    exact ⟨S,Prod.ext (funext (join_scores e C (norm x hx))) rfl⟩
  · have inj : Function.Injective X := join_inj e C hrm
    rw [card_image_of_injective _ inj]
    exact size
  · intro p
    rw [image_image]
    refine (card_le_card (image_mono _ (subset_univ F))).trans ?_
    exact (right_count hrm _ hb (join_count e C hb) p.1 p.2).trans (by omega)

end
end MatrixCompletion.Nonadaptive.Grid
