import MatrixCompletion.GridPad

/-! # A grid of symmetric rank-r cores

The entries on and above the diagonal vary independently. A single
spectral shift makes every core positive definite, and the two score
vectors after zero padding depend only on the coordinate supports.
-/
namespace MatrixCompletion.Nonadaptive.Grid
noncomputable section
open Finset Classical Leverage Matrix

variable {n m r d B : ℕ} {c : ℝ}

abbrev Upper (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}

private def orderPair (i j : Fin r) : Upper r :=
  ⟨(min i j,max i j),(min_le_left _ _).trans (le_max_left _ _)⟩

theorem count_upper (r : ℕ) : r*r ≤ 2 * Fintype.card (Upper r) := by
  let f (x : Bool × Upper r) := if x.1 then x.2.val else x.2.val.swap
  have sur : Function.Surjective f := by
    rintro ⟨i,j⟩
    rcases le_total i j with h|h
    · exact ⟨(true,⟨(i,j),h⟩),rfl⟩
    · exact ⟨(false,⟨(j,i),h⟩),rfl⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_surjective f sur

private def core (x : Upper r → Fin B) : Mat r r :=
  fun i j => (x (orderPair i j)).val

private theorem core_sym (x : Upper r → Fin B) : (core x).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp [core,orderPair,min_comm,max_comm]

private theorem core_inj : Function.Injective (core (r := r) (B := B)) := by
  intro x y h
  funext e
  rcases e with ⟨⟨i,j⟩,he⟩
  have le : i ≤ j := he
  have eq : orderPair i j = (⟨(i,j),le⟩ : Upper r) :=
    Subtype.ext (by simp [orderPair,min_eq_left le,max_eq_right le])
  apply Fin.ext
  have h' := congrFun (congrFun h i) j
  simpa only [core,eq,Nat.cast_inj] using h'

private theorem pad_score (h : r ≤ n) (Q : Mat r r) (hq : Q * Q.transpose = 1)
    (i : Fin n) :
    (∑ j, ((coord h * Q) i j)^2) = ∑ j, (coord h i j)^2 := by
  have gram : coord h * Q * (coord h * Q).transpose = coord h * (coord h).transpose := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hq, Matrix.one_mul]
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using congrFun (congrFun gram i) i

private theorem pad_gram (h : r ≤ n) (Q : Mat r r) (hq : Q.transpose * Q = 1) :
    (coord h * Q).transpose * (coord h * Q) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (coord h).transpose,
    coord_gram, Matrix.one_mul, hq]

theorem square_upper (hrm : r ≤ m) (hmn : m ≤ n) (hc : 0 < c)
    (bound : ProjectionBound n m r d c) : Fintype.card (Upper r) ≤ d := by
  refine projection_grid_two hc bound ?_
  intro B hb
  have hrn := hrm.trans hmn
  obtain ⟨t,_,spec⟩ := shift (core (r := r) (B := B)) core_sym
  let M (x : Upper r → Fin B) := core x + t • (1 : Mat r r)
  let X (x : Upper r → Fin B) := coord hrn * M x * (coord hrm).transpose
  let z : Scores n m := (fun i => ∑ j, (coord hrn i j)^2, fun i => ∑ j, (coord hrm i j)^2)
  have inj : Function.Injective X := by
    intro x y h
    apply core_inj
    apply add_right_cancel (b := t • (1 : Mat r r))
    ext i j
    simpa only [X,coord_right,coord_left,M] using
      congrFun (congrFun h (Fin.castLE hrn i)) (Fin.castLE hrm j)
  refine ⟨z,univ.image X,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨x,_,rfl⟩ := mem_image.mp hY
    obtain ⟨Q,v,g,g',pos,eq⟩ := spec x
    let S : CompactSVD (X x) r :=
      ⟨coord hrn * Q,coord hrm * Q,v,pad_gram hrn Q g,pad_gram hrm Q g,pos,by
        simp only [X,M,eq,Matrix.transpose_mul,Matrix.mul_assoc]⟩
    exact ⟨S,Prod.ext (funext (pad_score hrn Q g')) (funext (pad_score hrm Q g'))⟩
  · simp [card_image_of_injective _ inj]
  · intro e
    rw [image_image]
    have each (i j) : (univ.image (fun x => M x i j)).card ≤ B := by
      refine range_bound _ (fun k : Fin B => (k.val:ℝ) + (t • (1 : Mat r r)) i j) ?_
      exact fun x => ⟨x (orderPair i j),rfl⟩
    exact (right_count hrm _ hb (left_count hrn M hb each) e.1 e.2).trans (by omega)

theorem square (hrm : r ≤ m) (hmn : m ≤ n) (hc : 0 < c)
    (bound : ProjectionBound n m r d c) : r*r ≤ 2*d :=
  (count_upper r).trans (Nat.mul_le_mul_left _ (square_upper hrm hmn hc bound))

end
end MatrixCompletion.Nonadaptive.Grid
