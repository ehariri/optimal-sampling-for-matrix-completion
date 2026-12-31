import MatrixCompletion.FrProjectBox

/-! # Simultaneous control of finitely many affine ratio maps -/
namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset

/-- An arbitrarily large finite input set can avoid finitely many
exceptions and use a common small alphabet for all prescribed
invertible affine maps. -/
theorem small_affine (C : Finset (ℝ × ℝ)) (bad : Finset ℝ) (N : ℕ) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 4 * E.card ∧ (∀ e ∈ E, e ∉ bad) ∧
      ∀ f ∈ C, f.1 ≠ 0 → ∀ e ∈ E, f.1 * e + f.2 ∈ A := by
  obtain ⟨P,U,hp,hu,pnz,mul⟩ := real_box (C.image Prod.fst) 0
  let shifts := (C ×ˢ P).image (fun x => x.1.2/(x.1.1 * x.2))
  obtain ⟨Q,V,hq,hv,add⟩ := small_add_box shifts N
  let W := P ×ˢ Q
  let collisions := (W ×ˢ W).image
    (fun x => (x.2.1*x.2.2 - x.1.1*x.1.2)/(x.1.1-x.2.1))
  let avoid := (W ×ˢ bad).image (fun x => x.2 / x.1.1 - x.1.2)
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (collisions ∪ avoid)
  let f (x : ℝ × ℝ) := x.1 * (z+x.2)
  have inj : Set.InjOn f (W : Set _) := by
    intro x hx y hy e
    have xnz := pnz _ (mem_product.mp hx).1
    have key : x.1 = y.1 := by
      by_contra ne
      apply hz
      apply mem_union_left
      refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
      change (y.1*y.2-x.1*x.2)/(x.1-y.1) = _
      rw [div_eq_iff (sub_ne_zero.mpr ne)]
      unfold f at e
      linarith
    apply Prod.ext key
    unfold f at e
    rw [← key] at e
    exact add_left_cancel (mul_left_cancel₀ xnz e)
  refine ⟨W.image f,(U ×ˢ V).image f,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn inj]
    unfold W
    rw [card_product]
    exact hq.trans_le (Nat.le_mul_of_pos_left _ hp)
  · rw [card_image_of_injOn inj]
    refine card_image_le.trans ?_
    unfold W
    rw [card_product,card_product]
    exact (Nat.mul_le_mul hu hv).trans_eq (by ring)
  · intro e he bad'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    apply hz
    apply mem_union_right
    refine mem_image.mpr ⟨(x,f x),mem_product.mpr ⟨hx,bad'⟩,?_⟩
    have nz := pnz _ (mem_product.mp hx).1
    change f x / x.1 - x.2 = _
    rw [show f x = x.1 * (z+x.2) from rfl,mul_div_cancel_left₀ _ nz,add_sub_cancel_right]
  · intro a ha nz e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨xs,xt⟩ := mem_product.mp hx
    have hsh : a.2/(a.1*x.1) ∈ shifts := mem_image.mpr ⟨(a,x.1),mem_product.mpr ⟨ha,xs⟩,rfl⟩
    refine mem_image.mpr ⟨(a.1*x.1,a.2/(a.1*x.1)+x.2),mem_product.mpr
      ⟨mul _ (mem_image_of_mem _ ha) nz _ xs,add _ hsh _ xt⟩,?_⟩
    have := pnz _ xs
    simp only [f]
    field_simp
    ring

end
end MatrixCompletion.Nonadaptive.Projective
