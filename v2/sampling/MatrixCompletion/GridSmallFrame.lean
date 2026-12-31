import MatrixCompletion.CutBase

/-! # Planar rotation blocks with fixed leverage scores

The two parameters of each block lie on a circle. Its squared radius
can depend on the target. The scores only depend on the height of
the stack and the positions of its zero padding.
-/

namespace MatrixCompletion.Nonadaptive.PlanarGrid
noncomputable section
open Finset Classical Leverage

variable {n m g h : ℕ}

abbrev Coord := ℝ × ℝ
abbrev Rows (n g : ℕ) := (Fin g × Fin 2) ⊕ Fin (n - 2*g)

def layout (n g : ℕ) (fit : 2*g ≤ n) : Rows n g ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp [Rows]; omega)

def block (x : Coord) (i j : Fin 2) : ℝ :=
  if i = j then x.1 else if i = 0 then x.2 else -x.2

def stack (x : Fin g → Coord) : Rows n g → Fin 2 → ℝ
  | .inl (a,i) => block (x a) i
  | .inr _ => fun _ => 0

def raw (e : Rows n g ≃ Fin n) (x : Fin g → Coord) : Mat n 2 :=
  fun i j => stack x (e.symm i) j

def energies (e : Rows n g ≃ Fin n) : Fin n → ℝ :=
  fun i => Sum.elim (fun _ => 1/(g:ℝ)) (fun _ => 0) (e.symm i)

def Circle (x : Fin g → Coord) (s : ℝ) :=
  ∀ a, (x a).1^2 + (x a).2^2 = s

private theorem column_sum (x : Fin g → Coord) {s : ℝ} (hx : Circle x s)
    (a : Fin g) (i j : Fin 2) :
    ∑ u : Fin 2, block (x a) u i * block (x a) u j = if i = j then s else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,block,← hx a] <;> ring

private theorem normalize (e : Rows n g ≃ Fin n) (x : Fin g → Coord)
    (hg : 0 < g) {s : ℝ} (hs : 0 < s) (hx : Circle x s) :
    ∃ (U : Mat n 2) (c : ℝ), 0 < c ∧ U.transpose * U = 1 ∧
      (∀ i, ∑ k, (U i k)^2 = energies e i) ∧ ∀ i j, U i j * c = raw e x i j := by
  let c := Real.sqrt (g*s)
  have cp : 0 < c := by unfold c; positivity
  have sq : c^2 = g*s := Real.sq_sqrt (by positivity)
  let U : Mat n 2 := fun i j => raw e x i j / c
  refine ⟨U,c,cp,?_,?_,fun i j => div_mul_cancel₀ _ cp.ne'⟩
  · ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, div_mul_div_comm,← sum_div,← pow_two,sq]
    have gram : (∑ a, raw e x a i * raw e x a j) = if i = j then g*s else 0 := by
      unfold raw
      rw [e.symm.sum_comp (fun a => stack x a i * stack x a j),
          Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [stack,column_sum x hx,zero_mul,sum_const_zero,add_zero,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      split <;> simp
    rw [gram,Matrix.one_apply]
    split
    · exact div_self (by positivity)
    · exact zero_div _
  · intro i
    simp only [U, div_pow,← sum_div,sq,raw,energies]
    cases e.symm i with
    | inr => simp [stack]
    | inl a =>
      obtain ⟨a,u⟩ := a
      have row : ∑ k : Fin 2, block (x a) u k ^ 2 = s := by
        fin_cases u <;> simp [Fin.sum_univ_two,block,← hx a]
        ring
      simp only [stack,Sum.elim_inl,row]
      field_simp

def target (e : Rows n g ≃ Fin n) (f : Rows m h ≃ Fin m)
    (x : Fin g → Coord) (y : Fin h → Coord) := raw e x * (raw f y).transpose

theorem valid (e : Rows n g ≃ Fin n) (f : Rows m h ≃ Fin m)
    (hg : 0 < g) (hh : 0 < h) {x : Fin g → Coord} {y : Fin h → Coord} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx : Circle x s) (hy : Circle y t) :
    ∃ S : CompactSVD (target e f x y) 2, scores S = (energies e, energies f) := by
  obtain ⟨U,c,hc,gu,lu,eu⟩ := normalize e x hg hs hx
  obtain ⟨V,d,hd,gv,lv,ev⟩ := normalize f y hh ht hy
  have recn : target e f x y = U * Matrix.diagonal (fun _ : Fin 2 => c*d) * V.transpose := by
    ext i j
    rw [target,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Matrix.mul_diagonal]
    refine sum_congr rfl fun k _ => ?_
    rw [← eu,← ev]
    ring
  exact ⟨⟨U,V,_,gu,gv,fun _ => mul_pos hc hd,recn⟩, Prod.ext (funext lu) (funext lv)⟩

theorem entry (e : Rows n g ≃ Fin n) (f : Rows m h ≃ Fin m)
    (x : Fin g → Coord) (y : Fin h → Coord) (a : Fin g) (b : Fin h) (i j : Fin 2) :
    target e f x y (e (.inl (a,i))) (f (.inl (b,j))) =
      ∑ k, block (x a) i k * block (y b) j k := by
  simp only [target,Matrix.mul_apply,Matrix.transpose_apply,raw,Equiv.symm_apply_apply,stack]

/-- It suffices to encode the readings on active blocks. -/
theorem readings {ι : Type} [Fintype ι] {B : ℕ} (bp : 0 < B)
    (e : Rows n g ≃ Fin n) (f : Rows m h ≃ Fin m)
    (x : ι → Fin g → Coord) (y : ι → Fin h → Coord)
    (encode : ∀ a b i j, ∃ decode : Fin (2*B) → ℝ, ∀ u : ι, ∃ t,
      decode t = ∑ k, block (x u a) i k * block (y u b) j k)
    (v : Entry n m) :
    ((univ.image (fun u => target e f (x u) (y u))).image (fun X => X v.1 v.2)).card ≤
      2*B := by
  obtain ⟨r,c⟩ := v
  rw [image_image]
  have count : (univ : Finset (Fin (2*B))).card = 2*B := by simp
  rw [← count]
  obtain ⟨r,rfl⟩ := e.surjective r
  obtain ⟨c,rfl⟩ := f.surjective c
  let t : Fin (2*B) := ⟨0,by omega⟩
  rcases r with ⟨a,i⟩ | r
  · rcases c with ⟨b,j⟩ | c
    · obtain ⟨decode,hdec⟩ := encode a b i j
      apply card_le_card_of_surjOn decode
      rintro z hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      obtain ⟨l,hl⟩ := hdec u
      exact ⟨l,mem_univ _,hl.trans (entry e f (x u) (y u) a b i j).symm⟩
    · apply card_le_card_of_surjOn (fun _ => (0:ℝ))
      rintro z hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact ⟨t,mem_univ _,by simp [target,Matrix.mul_apply,raw,stack]⟩
  · apply card_le_card_of_surjOn (fun _ => (0:ℝ))
    rintro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact ⟨t,mem_univ _,by simp [target,Matrix.mul_apply,raw,stack]⟩

end
end MatrixCompletion.Nonadaptive.PlanarGrid
