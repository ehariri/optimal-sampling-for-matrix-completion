import Fast.ComparisonCanonical
import Fast.LinearizationCore

/-!
# First-order model on square matrices and consistency at every positive scale

The divided difference is the actual Fréchet derivative of the square
response. Its norm is bounded by the same uniform Lipschitz constant.
The proof works at repeated and zero singular values. In the canonical
process only positivity of the initial scale is needed to construct the
linearization, independently of any probabilistic bound.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Windows
open Filter Topology Asymptotics
noncomputable section
namespace Fast.Comparison

variable {n q : ℕ} {a : ℝ} {X : Mat n}

namespace Spectral

theorem filter_quadratic (ha : 0 < a) (X Z : Mat n) :
    ‖filter a (X+Z) - filter a X - Canonical.linear a X Z‖ ≤
      2*kernelConstant * ‖Z‖^2 / a :=
  quadratic_bound ha le_rfl (eigensystem_base (X+Z)) (eigensystem_base X)
    (eigensystem_output ha _) (eigensystem_output ha _)

theorem filter_derivative (ha : 0 < a) (X : Mat n) :
    HasFDerivAt (filter a) (Canonical.linear a X).toContinuousLinearMap X := by
  have hc : 0 < 2*kernelConstant := by linarith only [kernel_spec.1]
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ Y in 𝓝 X, ‖Y-X‖ < ε*a/(2*kernelConstant) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (show ∀ᶠ Y in 𝓝 X, Y ∈ Metric.ball X (ε*a/(2*kernelConstant)) from
        Metric.ball_mem_nhds X (by positivity))
  filter_upwards [he] with Y hY
  have h := filter_quadratic ha X (Y-X)
  rw [add_sub_cancel] at h
  apply h.trans
  rw [div_le_iff₀ ha, sq, ← mul_assoc]
  have hsmall := (lt_div_iff₀ hc).mp hY
  calc
    _ ≤ ε*a*‖Y-X‖ := mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hsmall.le)
      (norm_nonneg _)
    _ = _ := by ring

theorem filter_linear (ha : 0 < a) (X Z : Mat n) :
    ‖Canonical.linear a X Z‖ ≤ kernelConstant * ‖Z‖ := by
  have hk := zero_le_one.trans kernel_spec.1
  let L := (Canonical.linear a X).toContinuousLinearMap
  have hl : LipschitzWith ⟨kernelConstant,hk⟩ (filter (n := n) a) :=
    LipschitzWith.of_dist_le_mul (fun X Z => by
      rw [dist_eq_norm, dist_eq_norm]
      exact filter_lipschitz ha X Z)
  have h : ‖L‖ ≤ kernelConstant := (filter_derivative ha X).le_of_lipschitz hl
  exact L.le_of_opNorm_le h Z

end Spectral

namespace Canonical.Input
open Spectral

variable [NeZero n] (i : Input n) (Q : Jets n) (K : ℕ)

/-- Concrete choices for every field, including the normalized
singular block and annihilation of its complementary directions. -/
def linearization (ha : 0 < i.start) (k : ℕ) :
    Linearization (i.run Q K) i.M ((i.process Q K).B k) k :=
  (i.model Q K ha k).linearization (step_pos ha k) le_rfl

theorem projected_derivative (ha : 0 < i.start) (k : ℕ) (Z : Mat n) :
    ‖(i.run Q K).L k Z‖ ≤ kernelConstant * ‖(i.run Q K).proj k Z‖ := by
  have ht := (i.linearization Q K ha k).annihilate Z
  rw [map_sub, sub_eq_zero] at ht
  rw [ht]
  exact filter_linear (step_pos ha k) _ _

theorem actual_derivative (ha : 0 < i.start) (k : ℕ) :
    HasFDerivAt ((i.run Q K).F k) ((i.run Q K).L k).toContinuousLinearMap
      ((i.run Q K).u k) :=
  filter_derivative (step_pos ha k) _

/-- The actual numerical input, which differs from the comparison
input, has exactly the same normalized scalar response. -/
theorem implementation_target (ha : 0 < i.start) (k : ℕ) {Y : Sq n}
    (hy : action ((i.run Q K).input k) = (i.run Q K).scale (k+1) • Y) :
    action ((i.run Q K).F k ((i.run Q K).input k)) =
      (i.run Q K).scale (k+1) • H Y :=
  filter_target (step_pos ha k) hy

end Canonical.Input
end Fast.Comparison
