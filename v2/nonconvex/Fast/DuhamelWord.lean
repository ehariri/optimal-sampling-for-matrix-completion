import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic

/-! The ordered noncommutative word and the admissibility of each slot. -/

namespace Fast.Duhamel

/-- Boolean vectors of positive length, one choice at every slot. -/
abbrev Tags (q : ℕ) := Fin (q+1) → Bool

variable {A : Type*} [Monoid A]

/-- Alternating slots and input factors in their original order. -/
def word : (q : ℕ) → (Fin (q+1) → A) → (Fin q → A) → A
  | 0, D, _ => D 0
  | q+1, D, b => D 0 * b 0 * word q (Fin.tail D) (Fin.tail b)

/-- Every tagged slot is a contraction supported on Q. Untagged slots
are identities. -/
def Good [Norm A] (Q : A) {q : ℕ} (σ : Tags q) (D : Fin (q+1) → A) : Prop :=
  ∀ i, if σ i then Q * D i * Q = D i ∧ ‖D i‖ ≤ 1 else D i = 1

end Fast.Duhamel
