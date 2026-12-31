import MatrixCompletion.HigherFixedLower
import MatrixCompletion.GridFloor

/-! # Fixed-size randomized masks for higher ranks at every success level -/

namespace MatrixCompletion.Nonadaptive
variable {n m r : ℕ} {δ b : ℝ}

theorem higher_fixed_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (h : Feasible .fixed n m r δ b) :
    higherFixedRate n m r δ / 96 ≤ b :=
  higher_fixed_of_floor hr hrm hmn hd hu h (fixed_floor_eight hr hrm hmn hu h)

/-- The minimax fixed cardinality of an arbitrary randomized observation
pattern, with exact leverage scores provided to both rules. -/
theorem higher_fixed_all (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    higherFixedRate n m r δ / 96 ≤ budget .fixed n m r δ ∧
    budget .fixed n m r δ ≤ 8 * higherFixedRate n m r δ := by
  have hi := higher_fixed_upper (by omega : 0 < r) hmn hd hu
  have lo : ∀ x ∈ {x | Feasible .fixed n m r δ x}, higherFixedRate n m r δ / 96 ≤ x :=
    fun _ hx => higher_fixed_lower hr hrm hmn hd hu hx
  exact ⟨le_csInf ⟨_,hi⟩ lo,csInf_le ⟨_,lo⟩ hi⟩

end MatrixCompletion.Nonadaptive
