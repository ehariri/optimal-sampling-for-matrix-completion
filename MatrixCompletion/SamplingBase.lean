import Mathlib

/-! # The finite Bernoulli mask law used for sampling comparisons -/

namespace MatrixCompletion.Sampling
noncomputable section
open Finset Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independent inclusion of each element with probability `p`. -/
def bernSuccess (p : ℝ) (E : Finset α → Prop) : ℝ :=
  ∑ s : Finset α, if E s then p ^ s.card * (1-p)^(Fintype.card α - s.card) else 0

end
end MatrixCompletion.Sampling
