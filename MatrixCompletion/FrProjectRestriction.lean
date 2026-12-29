import MatrixCompletion.FrProjectGraph

/-! # A necessary condition on every four-entry strategy at the flat profile -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective Four

/-- Any four-entry design with positive uniform success on the flat
profile needs at least three distinct pairs and no common row in each
column among its positive-mass two-plus-two masks. -/
theorem four_entry_restriction {w : Weight 4 2} {δ : ℝ} (hd : δ < 1)
    (hw : IsLaw w) (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w) (j : Fin 2) :
    3 ≤ (used w j).card ∧ ∀ i, ∃ A ∈ used w j, i ∉ A := by
  by_contra! bad
  have thin : (used w j).card ≤ 2 ∨ ∃ i, ∀ A ∈ used w j, i ∈ A := by
    by_cases h : 3 ≤ (used w j).card
    · exact Or.inr (bad h)
    · exact Or.inl (by omega)
  obtain ⟨R,C,star,h⟩ := normalize_law fixed j thin
  have bound : RawBound (fun Ω => 0 < w Ω) (Eq (flat 4 2 2)) (1-δ) := by
    intro z hz F good
    subst z
    refine (ok.cut F good).trans (sum_le_sum ?_)
    intro Ω _
    split
    · have le : w Ω ≤ 1 :=
        (single_le_sum (f:=w) (fun x _ => hw.1 x) (mem_univ Ω)).trans_eq hw.2
      exact mul_le_of_le_one_left (by positivity) le
    · next no => rw [le_antisymm (le_of_not_gt no) (hw.1 Ω),zero_mul]
  exact sparse_obstruction R C h (sparse_restricted star) rfl
    (by have := sub_pos.mpr hd; positivity) (proj_of_raw (sub_pos.mpr hd) bound)

/-- A simultaneous obstruction for all 38 images at the flat profile
would force the upper endpoint for the first positive count, for both
the two-column and three-column problems. -/
theorem four_sparse_degree {d e : ℕ} (sparse : Sparse (fun _ _ => True))
    (small : FirstPositive 4 2 2 d) (large : FirstPositive 4 3 2 e) : d = 5 ∧ e = 5 := by
  have same := projective_padding (by decide) (by decide) small large
  have sizes := pointwise_two (by decide) (by decide) small
  have ne : d ≠ 4 := by
    rintro rfl
    obtain ⟨c,hc,bound⟩ := (fixed_positive_projective (by decide : 4 ≤ 4*2)).mp small.1
    exact sparse_obstruction (Equiv.refl _) (Equiv.refl _)
      (fun _ hp => ⟨hp,fun _ _ _ _ => trivial⟩) sparse trivial hc bound
  omega

end
end MatrixCompletion.Nonadaptive
