import Fast.RectRuntimeTrace
import Fast.RectTrajectoryPhysical

/-!
# The charged physical run computes the public estimator

The returned object for a partial mask consists of two thin factors.
Its dense readout in the accuracy statement is a mathematical matrix.
Full sampling returns the observed matrix directly.
-/

open Fast.Rect Fast.Recovery
open Fast.Gaussian (Seed)
noncomputable section
namespace Fast.RectRuntime

variable {a b r : ℕ} [NeZero (max a b)]
    (p : ℝ) (Ω : Finset (Phys a b)) (B : ArrayM a b) (y : Seed b r)

theorem trace_readout (hp : p ≠ 1) (h : Optimal.Ready (max a b) r) (k : ℕ) :
    Rect.estimate r p Ω B y (k+1) = RectTrajectory.readout (trace p Ω B y k).1 := by
  rw [Rect.estimate,if_neg hp,dif_pos h,RectTrajectory.output_eq_readout,
    (trace_spec p Ω B y k).1]

theorem estimate_spec (h : Optimal.Ready (max a b) r) (k : ℕ) :
    Rect.estimate r p Ω B y (k+1) =
      if p = 1 then observed Ω B else RectTrajectory.readout (trace p Ω B y k).1 := by
  split
  · next hp => rw [Rect.estimate,if_pos hp]
  · next hp => exact trace_readout p Ω B y hp h k

/-- Return the output object by the copy or partial-mask branch
and extract its mathematical value at the accuracy index. -/
def atAccuracy (ε : ℝ) : ArrayM a b :=
  if p = 1 then observed Ω B
  else RectTrajectory.readout (trace p Ω B y (iterations r ε - 1)).1

theorem accuracy_eq (h : p = 1 ∨ Optimal.Ready (max a b) r)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    atAccuracy p Ω B y ε = Rect.estimate r p Ω B y (iterations r ε) := by
  rcases h with hp | h
  · rw [atAccuracy,if_pos hp,Rect.estimate,if_pos hp]
  · have hpos := (iterations_spec h.positive he he').1
    exact (estimate_spec p Ω B y h (iterations r ε - 1)).symm.trans
      (congrArg (Rect.estimate r p Ω B y) (Nat.sub_add_cancel hpos))

theorem accuracy_and_cost {M : MatrixCompletion.Mat a b} {S : MatrixCompletion.CompactSVD M r}
    {μ ε : ℝ} (hrun : p = 1 ∨ Optimal.Ready (max a b) r)
    (hc : Rect.Costs a b Ω.card r p) (h : Recovers S μ (Rect.estimate r p Ω B y))
    (he : 0 < ε) (he' : ε < 1) :
    ‖atAccuracy p Ω B y ε - vec M‖ ≤ ε * ‖vec M‖ ∧
    (billed p Ω B y ε : ℝ) ≤ 24002400 * ((Ω.card:ℝ)*r+max a b*(r:ℝ)^2) *
      Real.log (2*(max a b:ℕ)) * Real.log (2*r/ε) ∧
    Rect.storage a b Ω.card r p ≤ 512*(Ω.card+max a b*r) := by
  rw [accuracy_eq p Ω B y hrun he he']
  exact ⟨h.2.2 ε he he',billed_bound p Ω B y hc he he',hc.1⟩

end Fast.RectRuntime
