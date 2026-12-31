import Fast.RectRuntimeStep
import Fast.RectRuntimeRate
import Fast.RectTrajectoryPhysicalBase

/-!
# Running cost along the physical trajectory

Each record consists of the next stored factors and the work spent
to obtain them. The work sums over time. All steps reuse the same
physical mask and the workspace bound is independent of the number
of iterations.
-/

open Fast.Rect Fast.Recovery
open Fast.Gaussian (Seed)
open Fast.RectTrajectory (physical rounded)
noncomputable section
namespace Fast.RectRuntime

variable {a b r : ℕ} (p : ℝ) (Ω : Finset (Phys a b)) (B : ArrayM a b) (y : Seed b r)

/-- One charged step, starting from the true rectangular state.
The fresh draw has b rows, and its grid is parameterized by max a b. -/
def trace (k : ℕ) : RectCost.Factors a b r × ℕ :=
  let c := Runtime.rounds (max a b)
  let draws := rounded (max a b) y
  let w := physical r c p Ω B draws k
  let z := Windows.step (RectCost.initialPhysical p Ω B) k
  next Ω.card c z (z⁻¹ • RectCost.input Ω p B w) (Gaussian.block (draws k)) w.W

theorem trace_spec (k : ℕ) :
    (trace p Ω B y k).1 =
      physical r (Runtime.rounds (max a b)) p Ω B (rounded (max a b) y) (k+1) ∧
    (trace p Ω B y k).2 ≤ stage a b Ω.card r (Runtime.rounds (max a b)) := by
  let c := Runtime.rounds (max a b)
  let draws := rounded (max a b) y
  let w := physical r c p Ω B draws k
  let z := Windows.step (RectCost.initialPhysical p Ω B) k
  rw [physical]
  exact next_spec Ω.card c z (z⁻¹ • RectCost.input Ω p B w)
    (Gaussian.block (draws k)) w.W w.bound

def trajectoryWork (ε : ℝ) :=
  Runtime.setup Ω.card (Runtime.rounds (max a b)) (iterations r ε) +
    ∑ k ∈ Finset.range (iterations r ε), (trace p Ω B y k).2

theorem trajectoryWork_le (ε : ℝ) :
    trajectoryWork p Ω B y ε ≤ operations a b Ω.card r ε :=
  Nat.add_le_add_left (Finset.sum_le_sum fun k _ => (trace_spec p Ω B y k).2) _

/-- Use the direct-copy branch exactly when the estimator does. -/
def billed (ε : ℝ) :=
  if p = 1 then 4*Ω.card else trajectoryWork p Ω B y ε

theorem billed_le (ε : ℝ) :
    billed p Ω B y ε ≤ Rect.charge a b Ω.card r p ε := by
  unfold billed Rect.charge
  split
  · exact le_rfl
  · exact trajectoryWork_le p Ω B y ε

theorem billed_bound (hc : Rect.Costs a b Ω.card r p)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    (billed p Ω B y ε : ℝ) ≤ 24002400 * ((Ω.card:ℝ)*r+max a b*(r:ℝ)^2) *
      Real.log (2*(max a b:ℕ)) * Real.log (2*r/ε) :=
  (Nat.cast_le.mpr (billed_le p Ω B y ε)).trans (hc.2 ε he he')

theorem billed_threshold (hc : Rect.Costs a b Ω.card r p)
    {D μ ε : ℝ} (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hm : (Ω.card:ℝ) ≤ 2*D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ)))
    (he : 0 < ε) (he' : ε < 1) :
    (billed p Ω B y ε : ℝ) ≤
      72007200 * D * μ * (max a b:ℕ) * (r:ℝ)^2 * Real.log (2*(max a b:ℕ))^2 *
        Real.log (2*r/ε) :=
  (Nat.cast_le.mpr (billed_le p Ω B y ε)).trans
    ((at_rate hn hr hD hμ hc hm).2 ε he he')

end Fast.RectRuntime
