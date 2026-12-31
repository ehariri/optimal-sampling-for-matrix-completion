import MatrixCompletion.FrProjectPad
import MatrixCompletion.FrProjectLayer
import MatrixCompletion.FrProjectLift

/-! # Reduction to projective columns for full-column-rank targets -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective
variable {n r k : ℕ}

/-- This reduction works for a selected set of profiles and a selected
mask family, including masks of different sizes. -/
theorem projective_reduction (p : Sample n r → Prop) (profiles : Scores n r → Prop) :
    (∃ c : ℝ, 0 < c ∧ RawBound p profiles c) ↔
      ∃ c : ℝ, 0 < c ∧ ProjBound p profiles c := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨_,by positivity,proj_of_raw hc h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,by positivity,raw_of_proj h⟩

/-- A finite witness to a small projective ratio can always be taken
nonempty and with common support. -/
theorem projective_zero (p : Sample n r → Prop) (profiles : Scores n r → Prop) :
    (¬ ∃ c : ℝ, 0 < c ∧ RawBound p profiles c) ↔
    ∀ ε : ℝ, 0 < ε → ∃ z, profiles z ∧ ∃ s, ∃ F : Finset (Mat n r), F.Nonempty ∧
      InProfile r z F ∧ (∀ X ∈ F, supp X = s) ∧ (∀ X ∈ F, normal X = X) ∧
      test p s F < ε * F.card := by
  rw [projective_reduction]
  unfold ProjBound
  push_neg
  constructor
  · intro bad ε he
    obtain ⟨z,hz,s,F,prof,sup,can,lt⟩ := bad ε he
    refine ⟨z,hz,s,F,?_,prof,sup,can,lt⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty,card_empty,Nat.cast_zero,mul_zero] at lt
    exact lt.not_ge (sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
  · intro h ε he
    obtain ⟨z,hz,s,F,_,prof,sup,can,lt⟩ := h ε he
    exact ⟨z,hz,s,F,prof,sup,can,lt⟩

theorem raw_fixed_bound {c : ℝ} :
    ProjectionBound n r r k c ↔
      RawBound (fun Ω : Sample n r => Ω.card = k) (fun _ => True) c := by
  have eq (F : Finset (Mat n r)) : raw (fun Ω => Ω.card = k) F =
      ∑ Ω : Sample n r, if Ω.card = k then ((F.image (sampleProj Ω)).card : ℝ) else 0 :=
    sum_congr rfl fun Ω _ => by by_cases h : Ω.card = k <;> simp [h]
  constructor
  · intro h z _ F prof
    rw [eq]; exact h _ _ prof
  · intro h z F prof
    rw [← eq]; exact h _ trivial _ prof

/-- The fixed-size threshold is unchanged by the projective tests at
full column rank. -/
theorem fixed_positive_projective (room : k ≤ n*r) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n r r δ k) ↔
      ∃ c : ℝ, 0 < c ∧ ProjBound (fun Ω : Sample n r => Ω.card = k) (fun _ => True) c := by
  rw [fixed_positive_iff room,← projective_reduction]
  simp only [raw_fixed_bound]

end
end MatrixCompletion.Nonadaptive
