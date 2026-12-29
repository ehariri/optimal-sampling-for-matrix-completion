import MatrixCompletion.GridBase
import MatrixCompletion.GridSmallAngle
import MatrixCompletion.GridSmallLift

/-! # Finite projection obstructions at ranks two and three -/

namespace MatrixCompletion.Nonadaptive
open PlanarGrid

variable {n m r d : ℕ} {c : ℝ}

/-- Use a common varying radius when the short side has at most two
blocks. For longer sides use the two angle grids. -/
theorem planar_grid (hm : 2 ≤ m) (hmn : m ≤ n) :
    Grid n m 2 (n/2 + max 2 (m/2) - 1) := by
  by_cases h : m/2 ≤ 2
  · rw [show n/2 + max 2 (m/2) - 1 = n/2 + 1 by omega]
    exact radius_grid hm (by omega) (by omega)
  rw [show n/2 + max 2 (m/2) - 1 = n/2 - 1 + m/2 by omega]
  exact angle_grid (by omega) (by omega) (by omega)

/-- A rank-two family has one free angle per pair of labels except
for the anchor, and at least one extra free parameter on the short side. -/
theorem projection_floor_two (hm : 2 ≤ m) (hmn : m ≤ n)
    (hc : 0 < c) (bound : ProjectionBound n m 2 d c) :
    n/2 + max 2 (m/2) - 1 ≤ d :=
  projection_grid_two hc bound (planar_grid hm hmn)

/-- Adjoining a new unit coordinate to both singular frames preserves
the number of targets and contributes only constant observations. -/
theorem projection_floor_three (hm : 3 ≤ m) (hmn : m ≤ n)
    (hc : 0 < c) (bound : ProjectionBound n m 3 d c) :
    (n-1)/2 + max 2 ((m-1)/2) - 1 ≤ d := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      exact projection_grid_two hc bound
        (lift_grid (planar_grid (n := n) (m := m) (by omega) (by omega)))

theorem projection_floor_small (hr : 2 ≤ r) (hsmall : r ≤ 3)
    (hrm : r ≤ m) (hmn : m ≤ n) (hc : 0 < c) (bound : ProjectionBound n m r d c) :
    n*r ≤ 32*d := by
  rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
  · have h := projection_floor_two hrm hmn hc bound
    omega
  · have h := projection_floor_three hrm hmn hc bound
    omega

end MatrixCompletion.Nonadaptive
