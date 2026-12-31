import MatrixCompletion.GridSpectral

/-! # Padding a coordinate grid by zero rows or columns -/
namespace MatrixCompletion.Nonadaptive.Grid
noncomputable section
open Finset Classical Leverage Matrix

variable {n m r B : ℕ}

/-- Coordinate inclusion into the ambient dimension. -/
def coord (h : r ≤ n) : Mat n r :=
  fun i j => if i = Fin.castLE h j then 1 else 0

theorem coord_gram (h : r ≤ n) : (coord h).transpose * coord h = 1 := by
  ext i j
  simp [Matrix.mul_apply,coord,Matrix.one_apply,eq_comm]

theorem coord_left (h : r ≤ n) (M : Mat r m) (i : Fin r) (j : Fin m) :
    (coord h * M) (Fin.castLE h i) j = M i j := by
  simp [Matrix.mul_apply,coord,ite_mul]

theorem coord_right (h : r ≤ m) (M : Mat n r) (i : Fin n) (j : Fin r) :
    (M * (coord h).transpose) i (Fin.castLE h j) = M i j := by
  simp [Matrix.mul_apply,coord,mul_ite]

variable {ι : Type} [Fintype ι]

theorem constant_bound (hb : 0 < B) (f : ι → ℝ) (a : ℝ) (h : ∀ i, f i = a) :
    (univ.image f).card ≤ B := by
  have sub : univ.image f ⊆ ({a} : Finset ℝ) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (h i)
  exact (card_le_card sub).trans (by simpa using hb)

theorem left_count (h : r ≤ n) (M : ι → Mat r m) (hb : 0 < B)
    (each : ∀ i j, (univ.image (fun x => M x i j)).card ≤ B) :
    ∀ i j, (univ.image (fun x => (coord h * M x) i j)).card ≤ B := by
  intro i j
  by_cases he : ∃ k, i = Fin.castLE h k
  · obtain ⟨k,rfl⟩ := he
    simp only [coord_left]
    exact each k j
  · push_neg at he
    exact constant_bound hb _ 0 fun x => by simp [Matrix.mul_apply,coord,he]

theorem right_count (h : r ≤ m) (M : ι → Mat n r) (hb : 0 < B)
    (each : ∀ i j, (univ.image (fun x => M x i j)).card ≤ B) :
    ∀ i j, (univ.image (fun x => (M x * (coord h).transpose) i j)).card ≤ B := by
  intro i j
  by_cases he : ∃ k, j = Fin.castLE h k
  · obtain ⟨k,rfl⟩ := he
    simp only [coord_right]
    exact each i k
  · push_neg at he
    exact constant_bound hb _ 0 fun x => by simp [Matrix.mul_apply,coord,he]

theorem range_bound (f : ι → ℝ)
    (g : Fin B → ℝ) (h : ∀ i, ∃ j, f i = g j) :
    (univ.image f).card ≤ B := by
  have sub : univ.image f ⊆ univ.image g := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,e⟩ := h i
    exact mem_image.mpr ⟨j,mem_univ _,e.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

end
end MatrixCompletion.Nonadaptive.Grid
