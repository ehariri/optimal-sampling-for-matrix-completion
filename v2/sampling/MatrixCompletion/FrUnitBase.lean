import MatrixCompletion.Foundations

/-! # Arithmetic rotations for rank two -/

namespace MatrixCompletion.Nonadaptive
open Classical Finset

/-- A discrete additive supply of unit complex rotations. Bounded shifts
are plentiful while the possible sums of squares remain controlled. -/
structure FrRotations (f : ℕ) (Δ C : ℝ) where
  Λ : AddSubgroup (Fin f → ℝ)
  finite : ∀ R : ℝ, {x : Λ | ∀ i, |x.val i| ≤ R}.Finite
  a : Λ → ℂ
  inj : Function.Injective a
  mul : ∀ x y, a (x+y) = a x * a y
  norm : ∀ x, ‖a x‖ = 1
  short : ∃ T : Finset Λ, 2^f ≤ T.card ∧ ∀ x ∈ T, ∀ i, |x.val i| ≤ Δ
  count : ∀ (s : ℕ) {H : ℝ}, 1 ≤ H → ∀ F : Finset (Fin s → Λ),
    (∀ x ∈ F, ∀ j i, |(x j).val i| ≤ 2*H) →
    ((F.image fun x => ∑ j, (a (x j))^2).card : ℝ) ≤
      Real.exp (C*f*(H+Real.log ((s:ℝ)+1)))

end MatrixCompletion.Nonadaptive
