import MatrixCompletion.BorDimensionBase

/-! # Coloring the components of a Gram matrix

All active rows in the same component receive a common positive color.
Rows from distinct components are orthogonal, so at most r such colors
are needed for the Gram matrix of vectors with r coordinates.
-/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Finset Classical Matrix Module

variable {n r : ℕ}

/-- Encode every separated cut using at most r active colors and the
distinguished color zero for all zero rows. -/
theorem coloring (U : Mat n r) :
    ∃ w : Fin n → Fin (r+1),
      (∀ i j, (U * U.transpose) i j ≠ 0 → (w i ≠ 0 ∧ w i = w j)) ∧
      (∀ Q : Mat n n, (∀ i j, Q i j ≠ 0 → (w i ≠ 0 ∧ w i = w j)) →
        ∀ s, separated (U * U.transpose) s → separated Q s) := by
  let P := U * U.transpose
  let Cuts := {s : Fin n → Prop // separated P s}
  let label (i : Fin n) (s : Cuts) : Prop := s.val i
  have same (i j : Fin n) (h : P i j ≠ 0) : label i = label j :=
    funext fun s => propext (s.property i j h)
  let Active := {i : Fin n // U i ≠ 0}
  let key (i : Active) := label i.val
  let C := Set.range key
  let name : Active → C := Set.rangeFactorization key
  letI : Fintype C := Fintype.ofSurjective name Set.rangeFactorization_surjective
  have hs : Function.Surjective name := Set.rangeFactorization_surjective
  choose rep hrep using hs
  let v (a : C) := U (rep a).val
  have horth (a b : C) (hne : a ≠ b) : v a ⬝ᵥ v b = 0 := by
    by_contra h
    have he : name (rep a) = name (rep b) := Subtype.ext (same _ _ h)
    exact hne ((hrep a).symm.trans (he.trans (hrep b)))
  have hind : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    have he := congrArg (fun z => z ⬝ᵥ v a) hg
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at he
    rw [sum_eq_single a] at he
    · exact (mul_eq_zero.mp he).resolve_right
        (fun h => (rep a).property (dotProduct_self_eq_zero.mp h))
    · intro b _ hne
      rw [horth b a hne, mul_zero]
    · simp
  have hcard : Fintype.card C ≤ Fintype.card (Fin r) := by
    simpa only [finrank_pi] using hind.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let w (i : Fin n) : Fin (r+1) := if h : U i ≠ 0 then (e (name ⟨i,h⟩)).succ else 0
  refine ⟨w,?_,?_⟩
  · intro i j hij
    have nz : U i ⬝ᵥ U j ≠ 0 := hij
    have hi : U i ≠ 0 := fun h => nz (by rw [h, zero_dotProduct])
    have hj : U j ≠ 0 := fun h => nz (by rw [h, dotProduct_zero])
    have he : name ⟨i,hi⟩ = name ⟨j,hj⟩ := Subtype.ext (same i j hij)
    simp only [w, dif_pos hi, dif_pos hj, he]
    exact ⟨Fin.succ_ne_zero _, trivial⟩
  · intro Q hQ s hs' i j hij
    obtain ⟨hi,he⟩ := hQ i j hij
    have hni : U i ≠ 0 := fun h => hi (by simp [w,h])
    have hnj : U j ≠ 0 := fun h => hi (by rw [he]; simp [w,h])
    simp only [w,dif_pos hni,dif_pos hnj] at he
    have he' : label i = label j := congrArg Subtype.val
      (e.injective (Fin.succ_injective r he))
    exact iff_of_eq (congrFun he' ⟨s,hs'⟩)

end
end MatrixCompletion.Nonadaptive.BorDimension
