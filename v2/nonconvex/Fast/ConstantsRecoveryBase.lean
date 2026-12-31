import Fast.ConstantsSampling
import Fast.NumericsProcedure
import Fast.GaussianRun
import Fast.RawFramesModel

/-!
# From a single accepted mask and a sequence of draws to recovery

There are exactly two families of mask failures, the tangent geometry
and the list of comparison tests. The numerical calculation uses the
same rank and degree choice as the analytic estimate. Its only random
starting requirement is imposed at the occupied scales.
-/

open Finset Fast.Recovery Fast.Comparison Fast.Comparison.Canonical Fast.Isometry
open Fast.Comparison.Spectral
noncomputable section
namespace Fast.Constants

variable {n r : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {C μ p η δ θ : ℝ} {Q : Jets n}

theorem Setup.numerics (h : Setup n r μ p C η δ θ) : Numerics.Setup n r (cutoff n) :=
  ⟨by have := h.dimension; omega, h.rank_pos,h.rank_le,h.doubling,h.core,
    by linarith only [h.differential,kernel_pos]⟩

theorem Setup.raw (h : Setup n r μ p C η δ θ) (inc : MatrixCompletion.Incoherent S μ) :
    Raw.Model ℂ (RawFrames.u S) (cutoff n) (μ*r/n) p θ :=
  RawFrames.model S (by have := h.dimension; omega) h.incoherence inc
    h.p_pos h.p_le h.small h.θ_pos.le h.rates.theta_le

/-- Auxiliary run data. The trajectory X is arbitrary and may depend on
every draw. All reference coefficients and projections are derived from it
or from the fixed target by the canonical comparison construction. -/
def data (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ)
    (Ω : Finset (Entry n)) (X : ℕ → Mat n) : Input n :=
  ⟨Ω,p,M,r,S,μ,δ,η,X⟩

variable [NeZero n]

def bad (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ)
    (Q : Jets n) (b : Bool) (Ω : Finset (Entry n)) : Prop :=
  if b then ¬ Geometry S μ p δ Ω
  else ¬ Coefficients.Listed S μ p η (array M p Q (cutoff n)) Ω

/-- A uniform tail bound for each of the two exceptional events. -/
theorem Setup.bad_bound (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ)
    (inp : Coefficients.Inputs S μ p Gevrey.alpha C Raw.B θ (array M p Q (cutoff n)))
    (b : Bool) :
    MaskAverage.probability p (bad S μ p η δ Q b) ≤ 1/(n:ℝ)^20 := by
  cases b with
  | false => exact h.coefficient_failure inp
  | true => exact h.geometry_failure inc

theorem of_accepted {Ω : Finset (Entry n)}
    (h : ∀ b ∈ univ, ¬ bad S μ p η δ Q b Ω) :
    Geometry S μ p δ Ω ∧ Coefficients.Listed S μ p η (array M p Q (cutoff n)) Ω :=
  ⟨not_not.mp (h true (mem_univ _)),not_not.mp (h false (mem_univ _))⟩

/-- Deterministic passage to the actual rank, leverage and error guarantees.
There is a finite relative-accuracy index and also a limit at infinite time. -/
theorem Setup.deterministic (h : Setup n r μ p C η δ θ)
    (t : Taylor M Q (cutoff n) C Gevrey.alpha)
    {Ω : Finset (Entry n)} {X : ℕ → Mat n} {z : Gaussian.Seed n r}
    (g : Geometry S μ p δ Ω)
    (hl : Coefficients.Listed S μ p η (array M p Q (cutoff n)) Ω)
    (x₀ : X 0 = 0)
    (hcalc : Gaussian.Calculations ((data S μ p η δ Ω X).run Q (cutoff n)) (cutoff n) z)
    (tests : Gaussian.Tests ((data S μ p η δ Ω X).run Q (cutoff n)) S z) :
    Gaussian.Recovers (vector M) μ r X := by
  let i := data S μ p η δ Ω X
  have hreg := h.regime i rfl rfl rfl
  have hs : Successful (i.run Q (cutoff n)) i.η :=
    Gaussian.successful (hreg.parameters Q) g h.doubling hreg.floor le_rfl hcalc tests
  exact (Input.recovery hreg g t hl x₀ hs).2

end Fast.Constants
