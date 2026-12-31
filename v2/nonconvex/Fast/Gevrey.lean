import Fast.GevreyArithmetic
import Fast.GevreyCFC

/-!
# The cutoff, normalized Fourier moments and spectral derivative

The main scalar theorem is scalar_filter below. Its density uses angular
frequency and includes the Jacobian. The imported symmetric_filter_bounds
supplies the actual symmetric matrix Fréchet derivative and both Frobenius
bounds, with the constant quantified before the dimension. The regularized
small-core multiplier is covered by core_identity, core_lipschitz and
approxCore_error.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff Nat
namespace Fast.Gevrey

/-- The scalar estimates with one common numerical constant. -/
theorem scalar_filter :
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (∀ x : ℝ, (∫ u : ℝ, ghat u * Complex.exp (Complex.I * u * x)) = (g x : ℂ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (∀ x, ‖iteratedDeriv n g x‖ ≤ C ^ (n+1) * (n ! : ℝ) ^ (1 + alpha)) ∧
      Integrable (fun u => |u| ^ n * ‖ghat u‖) ∧
      (∫ u, |u| ^ n * ‖ghat u‖) / (n ! : ℝ) ≤ C ^ (n+1) * (n ! : ℝ) ^ alpha ∧
      (∫ u : ℝ, (Complex.I * u) ^ n * ghat u) + (if n = 1 then (1 : ℂ) else 0) = 0 := by
  obtain ⟨hc,hk,A,ha,hd⟩ := gevrey_filter
  obtain ⟨B,hb,hm⟩ := fourier_moments
  refine ⟨hc,hk,filter_inversion,max A B,ha.trans (le_max_left _ _),?_⟩
  intro n
  refine ⟨fun x => (hd n x).trans ?_, (hm n).1, (hm n).2.trans ?_, identity_cancellation n⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans ha)
      (le_max_left _ _) _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hb)
      (le_max_right _ _) _) (by positivity)

end Fast.Gevrey

