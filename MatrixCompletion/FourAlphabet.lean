import MatrixCompletion.FourLabels

/-! # One simultaneous alphabet for all the perturbed ratio differences -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {X : Mat n 2} {w : Fin 2 → ℝ} {a b : Fin n} {j : Fin 2}
open private coef from MatrixCompletion.FourLabels

private theorem diff_eq (xa : X a j ≠ 0) (p : Preserves X w) :
    diff a b j X w = ((coef a b j X).1 * w j + (coef a b j X).2)⁻¹ := by
  let D := X b (1-j) * X a j - X b j * X a (1-j)
  have h : (coef a b j X).1 * w j + (coef a b j X).2 =
      mix X w a j * X a j / D := by
    simp only [coef,div_mul_eq_mul_div,← add_div, D, mix,Matrix.of_apply]
    congr 1
    ring
  rw [h,inv_div,diff]
  have hne := (p a j).mpr (Or.inl xa)
  field_simp
  simp only [mix,Matrix.of_apply,D]
  ring

open private Diagonal.far_affine from MatrixCompletion.FourDiagonalPool in
theorem label_pool (F : Finset (Mat n 2)) (N : ℕ) {M : ℝ} (mp : 0 < M) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 7 * E.card ∧
      (∀ e ∈ E, M ≤ |e|) ∧ ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) →
      Preserves X w → ∀ a b j, label a b j X w ∈ A := by
  let C := (F ×ˢ (univ : Finset (Fin n × Fin n × Fin 2))).image
    fun t => coef t.2.1 t.2.2.1 t.2.2.2 t.1
  obtain ⟨E,A,sz,bnd,ok,h⟩ := Diagonal.far_affine C ∅ N mp
  let L := insert (1:ℝ) (insert (-1) (insert 0 (A.image Inv.inv)))
  refine ⟨E,L,sz,?_,fun e he => (ok e he).2,?_⟩
  · have u : L.card ≤ (A.image Inv.inv).card + 3 := by
      unfold L
      have g := card_insert_le (1:ℝ) (insert (-1) (insert 0 (A.image Inv.inv)))
      have j := card_insert_le (-1:ℝ) (insert 0 (A.image Inv.inv))
      have k := card_insert_le 0 (A.image Inv.inv)
      omega
    have t : (A.image Inv.inv).card ≤ A.card := card_image_le
    omega
  intro X hx w hw p a b j
  have one (a b : Fin n) (xa : X a j ≠ 0) : diff a b j X w ∈ L := by
    rw [diff_eq xa p]
    refine mem_insert_of_mem (mem_insert_of_mem ?_)
    by_cases c : (coef a b j X).1 = 0
    · have d : (coef a b j X).2 = 0 := by
        simp only [coef,div_eq_zero_iff] at c ⊢
        exact Or.inr (c.resolve_left (pow_ne_zero _ xa))
      simp [c,d]
    have t : coef a b j X ∈ C := mem_image.mpr
      ⟨(X,a,b,j),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
    exact mem_insert_of_mem (mem_image_of_mem _ (h _ t c _ (hw j)))
  unfold label
  split_ifs with ha hb
  · exact one _ _ ha
  · exact one _ _ hb
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_insert_self ..)

end
end MatrixCompletion.Nonadaptive.Four
