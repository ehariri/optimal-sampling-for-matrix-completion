import Fast.ComparisonCertificate
import Fast.LinearizationFilter
import Fast.DuhamelReal

/-!
# Real ordered Duhamel coefficients in the canonical comparison

The purely deterministic condition on jets can be supplied by any
isometric real form of the operator algebra for which the complex
response agrees with the square filter on real symmetric dilations.
Only this identification and self-adjointness on dilations are needed
beyond the abstract real-form interface. The argument uses the same
coefficient maps at all positive scales, with normalized base point.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Windows Fast.Duhamel
noncomputable section
namespace Fast.Comparison.Canonical

variable {n : ℕ} {A : Type*} [CStarAlgebra A] [Nontrivial A] [FiniteDimensional ℝ A]
    {e : Sq (2*n) →ₗᵢ[ℝ] A}

/-- The comparison uses a normalized target, not a norm bound
on the top singular value at the current iteration. -/
theorem centered_eq (M : MatrixCompletion.Mat n n) {a : ℝ} (ha : 0 < a) (Z : Mat n) :
    centered M a (double n Z) =
      double n (Spectral.filter 1 (a⁻¹ • vector M + Z)) - double n (a⁻¹ • vector M) := by
  have hv : vector M + a • Z = a • (a⁻¹ • vector M + Z) := by
    rw [smul_add, smul_inv_smul₀ ha.ne']
  rw [centered, map_smul, extract_double, hv, Spectral.scale_filter ha, map_sub,
    map_smul, smul_sub, inv_smul_smul₀ ha.ne', map_smul]

def jets (e : Sq (2*n) →ₗᵢ[ℝ] A) (hs : ∀ X, IsSelfAdjoint (e (double n X)))
    (M : MatrixCompletion.Mat n n) : Jets n :=
  fun a => RealForm.Q e (hs (a⁻¹ • vector M))

/-- Use any valid uniform moment constant, so the same bound can be
fixed before the ambient dimension is chosen. -/
theorem taylor_of_estimates (r : RealForm e)
    (hs : ∀ X, IsSelfAdjoint (e (double n X)))
    (hf : ∀ X, Duhamel.response (e (double n X)) = e (double n (Spectral.filter 1 X)))
    {C : ℝ}
    (h : ∀ (x : Sq (2*n)) (hx : IsSelfAdjoint (e x)) (K : ℕ),
      TermBound K C Gevrey.alpha (RealForm.Q e hx) ∧
      ∀ b : Sq (2*n), IsSelfAdjoint (e (x+b)) →
        ‖RealForm.filter e (x+b) - x - full (RealForm.Q e hx) K b‖ ≤
          C^(K+2) * ((K+1).factorial : ℝ)^Gevrey.alpha * ‖b‖^(K+1))
    (M : MatrixCompletion.Mat n n) (K : ℕ) :
    Taylor M (jets e hs M) K C Gevrey.alpha := by
  refine ⟨fun a _ => (h _ (hs (a⁻¹ • vector M)) K).1, ?_⟩
  intro a ha Z hz
  obtain ⟨z,rfl⟩ := hz
  let X := a⁻¹ • vector M
  have h₀ : IsSelfAdjoint (e (double n X + double n z)) := by
    rw [← map_add]
    exact hs _
  have h₁ : RealForm.filter e (double n X + double n z) = double n (Spectral.filter 1 (X+z)) := by
    apply e.injective
    rw [r.map_filter h₀, ← map_add, hf]
  have h₂ := (h _ (hs X) K).2 (double n z) h₀
  rw [h₁] at h₂
  rw [centered_eq M ha]
  exact h₂

theorem taylor_of_real_form (r : RealForm e)
    (hs : ∀ X, IsSelfAdjoint (e (double n X)))
    (hf : ∀ X, Duhamel.response (e (double n X)) = e (double n (Spectral.filter 1 X))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : MatrixCompletion.Mat n n) (K : ℕ),
      Taylor M (jets e hs M) K C Gevrey.alpha := by
  obtain ⟨C,hC,h⟩ := r.estimates
  exact ⟨C,hC,taylor_of_estimates r hs hf h⟩

end Fast.Comparison.Canonical
