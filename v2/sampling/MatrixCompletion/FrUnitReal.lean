import MatrixCompletion.FrUnit
import MatrixCompletion.FrUnitPlaces

/-! # Arithmetic input reduced to the classical totally real tower theorem

Only the existence of totally real fields of unbounded degree and bounded
root discriminant is used. They need not be nested, and the hypothesis
prescribes no relative extensions, involutions, units, or generators.
-/

namespace MatrixCompletion.Nonadaptive
open Module NumberField

namespace FrUnit

/-- The bounded-root-discriminant consequence of a totally real infinite
unramified class field tower. -/
def RealTower : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F)
    (_ : IsTotallyReal F), N ≤ finrank ℚ F ∧ |(discr F : ℝ)| ≤ B ^ finrank ℚ F

/-- Adjoining a cube root of 2 and a square root of −1 supplies the required
signature and symmetry while costing a constant in root discriminant. -/
theorem RealTower.tower (h : RealTower) : Tower := by
  obtain ⟨B,hB,t⟩ := h
  refine ⟨B * growth Seed.cubic.z * growth Seed.quad.z,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB (one_le_growth _))
      (one_le_growth _), ?_⟩
  intro N
  obtain ⟨F,ff,nf,tr,hf,hF⟩ := t N
  exact ⟨finrank ℚ F,hf,Seed.L F,inferInstance,inferInstance,⟨Seed.data hB hF⟩⟩

end FrUnit

/-- The arithmetic rotation supply, conditional only on the classical
existence theorem for totally real fields of bounded root discriminant. -/
theorem real_tower_rotations (h : FrUnit.RealTower) :
    ∃ Δ C : ℝ, 1 ≤ Δ ∧ 1 ≤ C ∧ ∀ N : ℕ, ∃ f : ℕ, N ≤ f ∧ Nonempty (FrRotations f Δ C) :=
  tower_rotations h.tower

end MatrixCompletion.Nonadaptive
