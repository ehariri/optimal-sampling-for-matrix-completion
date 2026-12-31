import MatrixCompletion.FrProjectObs

/-! # The exceptional rotation through a half turn -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective

/-- At the pole the bottom two rows are negatives of the top two.
The projective observation on all four top positions therefore
determines the canonical representative. -/
theorem pole_small {R : Equiv.Perm (Fin 4)} {F G : Finset (Mat 4 2)} {s : Sample 4 2}
    {u v : Mat 4 2 → ℝ} (sub : G ⊆ F) (prof : ∀ X ∈ G, supp X = s)
    (rot : ∀ X ∈ G, Rot R X (u X) (v X)) (pole : ∀ X ∈ G, u X = -1)
    (nz : ∀ X ∈ G, ∀ j, ∃ i, X i j ≠ 0) (can : ∀ X ∈ G, normal X = X) :
    (G.card : ℝ) ≤ 2 * amount s F := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨Z,hZ⟩
  · simpa only [card_empty,Nat.cast_zero] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (amount_nn s F))
  let Ω : Sample 4 2 := ({R 0,R 1} : Finset (Fin 4)) ×ˢ univ
  have size : Ω.card = 4 := by simp [Ω,card_product]
  have h₀ (j) : (R 0,j) ∈ Ω := by simp [Ω]
  have h₁ (j) : (R 1,j) ∈ Ω := by simp [Ω]
  have hits : meets s Ω := by
    intro j
    rw [← prof Z hZ]
    rcases pivot (rot Z hZ) (nz Z hZ j) with h | h
    · exact ⟨_,mem_supp.mpr h,h₀ j⟩
    · exact ⟨_,mem_supp.mpr h,h₁ j⟩
  have neg (X) (hx : X ∈ G) (j) :
      X (R 2) j = -X (R 0) j ∧ X (R 3) j = -X (R 1) j := by
    have unit := (rot X hx).1
    rw [pole X hx] at unit
    have vz : v X = 0 := by nlinarith only [unit]
    simpa [pole X hx,vz] using (rot X hx).2 j
  rw [← image_id (s:=G)]
  refine tiny sub id (fun _ => false) size hits ?_
  intro X hx Y hy eq _
  apply same_normal R (can X hx) (can Y hy)
  intro j
  have a := measured eq (h₀ j)
  have b := measured eq (h₁ j)
  refine ⟨_,div_ne_zero (factor_ne Y Ω j) (factor_ne X Ω j),fun i => ?_⟩
  rw [← mul_div_assoc,eq_div_iff (factor_ne X Ω j)]
  fin_cases i
  · exact a
  · exact b
  · change X (R 2) j * factor X Ω j = Y (R 2) j * factor Y Ω j
    simpa only [neg_mul,(neg X hx j).1,(neg Y hy j).1] using congrArg Neg.neg a
  · change X (R 3) j * factor X Ω j = Y (R 3) j * factor Y Ω j
    simpa only [neg_mul,(neg X hx j).2,(neg Y hy j).2] using congrArg Neg.neg b

end
end MatrixCompletion.Nonadaptive.Four
