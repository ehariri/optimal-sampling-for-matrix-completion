import Fast.Mixtures
import Fast.CoeffCost

/-!
# The matrix-valued hull for one ordered forest

Scalar phases are unrestricted in the disc of admissible mass. Tree
and forest order refers to multiplication order, before reversing the
second arm of each active slot. The hull is in the space of whole
functions on observation masks.
-/

noncomputable section
namespace Fast.Atoms
open Finset Oriented Coefficients Expansion
open scoped Matrix Matrix.Norms.L2Operator Classical

abbrev Mat (n : ℕ) := Matrix (Label n) (Label n) ℂ
abbrev Rand (n : ℕ) := Finset (Entry n) → Mat n

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n k K q : ℕ} {p α C h θ : ℝ} {u : Label n → E} {s : Shape}

def trees (u : Label n → E) (p C α : ℝ) (s : Shape) : Set (Rand n) :=
  {X | X = 0 ∨ ∃ t : Node ℂ E, t.semantic = s ∧ ∃ z : ℂ, ‖z‖ ≤ cost C α s ∧
      ∀ Ω, X Ω = z • t.mat u (cross p Ω)}

def forests (u : Label n → E) (p C α : ℝ) (s : Shape) : Set (Rand n) :=
  {X | X = 0 ∨ ∃ ts : List (Node ℂ E), Raw.semantic ts = s ∧ ∃ z : ℂ, ‖z‖ ≤ cost C α s ∧
      ∀ Ω, X Ω = z • rowMatrix u ts (cross p Ω)}

abbrev Tree (u : Label n → E) (p C α : ℝ) (s : Shape) :=
  closedConvexHull ℝ (trees u p C α s)

abbrev Forest (u : Label n → E) (p C α : ℝ) (s : Shape) :=
  closedConvexHull ℝ (forests u p C α s)

theorem local_cost (hC : 0 ≤ C) (α : ℝ) (s : Shape) (i : Fin s.degree) :
    |C^(s.q i + 1) * ((s.q i).factorial : ℝ)^α| ≤
    C^(s.q i + 1) * ((s.q i).factorial : ℝ)^α :=
  (abs_of_nonneg (by positivity)).le

variable [FiniteDimensional ℂ E]
end Fast.Atoms
