import MatrixCompletion.SamplingBase
import MatrixCompletion.Foundations

/-! # Observation masks and unique nuclear-norm recovery -/

namespace MatrixCompletion.Sampling

variable {n₁ n₂ : ℕ}

/-- The generic Bernoulli comparison uses the same law as the matrix theorem. -/
theorem bernSuccess_eq_eventProbability (p : ℝ) (E : Sample n₁ n₂ → Prop) :
    bernSuccess p E = eventProbability p E := by
  classical
  simp only [bernSuccess, eventProbability, bernoulliWeight, Entry,
    Fintype.card_prod, Fintype.card_fin]

/-- More observations shrink the feasible set, preserving uniqueness. -/
theorem uniqueRecovery_monotone (M : Mat n₁ n₂) :
    Monotone (fun Ω => UniqueRecovery Ω M) := by
  intro s t hst h X hx ne
  exact h X (fun e he => hx e (hst he)) ne

end MatrixCompletion.Sampling
