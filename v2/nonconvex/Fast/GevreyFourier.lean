import Fast.GevreyFilter
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory Real
open scoped Topology ContDiff Nat FourierTransform

/-!
# Fourier analysis in angular frequency

Mathlib's Fourier integral uses cycles per unit length. The density below
includes the change of argument and the Jacobian for angular frequency.
We control the n-th and (n+2)-th moments together by an integrable multiple
of the Cauchy density. This avoids a split at the origin.
-/

noncomputable section
namespace Fast.Gevrey

def G (x : ℝ) : ℂ := g x

theorem smooth_G : ContDiff ℝ ∞ G :=
  Complex.ofRealCLM.contDiff.comp controlled_g.1

theorem deriv_G (n : ℕ) :
    iteratedDeriv n G = fun x => ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd := controlled_g.1.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)) x
    exact hd.hasDerivAt.ofReal_comp.deriv

private theorem deriv_G_off (n : ℕ) (x : ℝ) (hx : x ∉ Icc (-2 : ℝ) 2) :
    iteratedDeriv n G x = 0 := by
  have ht : 2 < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
  have he : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)]
      with z hz
    exact g_zero (le_of_lt hz)
  simp only [deriv_G, he.iteratedDeriv_eq n, iterated_zero, Pi.zero_apply, Complex.ofReal_zero]

theorem integrable_deriv_G (n : ℕ) : Integrable (iteratedDeriv n G) := by
  apply (smooth_G.continuous_iteratedDeriv n (nat_le_infty _)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  exact fun x hx => by_contra (fun hn => hx (deriv_G_off n x hn))

/-- The Fourier density in the normalization g(x) = ∫ ĝ(u) exp(iux) du. -/
def density (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  (2*π)⁻¹ • 𝓕 F (u/(2*π))

def ghat := density G

theorem continuous_ghat : Continuous ghat := by
  have hG : Integrable G := by simpa using integrable_deriv_G 0
  have hc : Continuous (𝓕 G) := VectorFourier.fourierIntegral_continuous
    (L := innerₗ ℝ) continuous_fourierChar (innerSL ℝ).continuous₂ hG
  exact continuous_const.smul (hc.comp (continuous_id.div_const _))

theorem density_deriv (n : ℕ) (u : ℝ) :
    density (iteratedDeriv n G) u = (Complex.I * u) ^ n * ghat u := by
  have hf := fourierIntegral_iteratedDeriv (N := ⊤) smooth_G
    (fun i _ => integrable_deriv_G i) (n := n) le_top
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have he : 2 * (π : ℂ) * Complex.I * ↑(u / (2*π)) = Complex.I * ↑u := by
    push_cast
    field_simp
  unfold ghat density
  simp only [hf, he, smul_eq_mul, Complex.real_smul]
  ring

theorem ghat_power (n : ℕ) (u : ℝ) :
    ‖density (iteratedDeriv n G) u‖ = |u| ^ n * ‖ghat u‖ := by
  rw [density_deriv, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

private theorem ghat_bound {A : ℝ} (ha : ∀ x, Bound g A x) (n : ℕ) (u : ℝ) :
    |u| ^ n * ‖ghat u‖ ≤ (2*π)⁻¹ * (4 * (A ^ (n+1) * weight n)) := by
  rw [← ghat_power, density, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr two_pi_pos.le)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm
    fourierChar volume (innerₗ ℝ) (iteratedDeriv n G) _).trans ?_
  have off : ∀ x, x ∉ Icc (-2 : ℝ) 2 → ‖iteratedDeriv n G x‖ = 0 :=
    fun x hx => by rw [deriv_G_off n x hx, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Icc (-2 : ℝ) 2) (f := fun x => ‖iteratedDeriv n G x‖)
    (C := A ^ (n+1) * weight n) isCompact_Icc.measure_lt_top (fun x _ => by
      simp only [Real.norm_of_nonneg (norm_nonneg _), deriv_G, Complex.norm_real]
      exact ha x n)
  rw [Real.norm_eq_abs, volume_real_Icc] at h
  norm_num at h
  rw [mul_comm 4]
  exact (le_abs_self _).trans h

theorem shift_weight (n : ℕ) :
    weight (n+2) ≤ 16 ^ (n+1) * weight n := by
  let k := ((n : ℝ) + 1 + 1)*((n : ℝ) + 1)
  have hk : 1 ≤ k :=
    one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
      (le_add_of_nonneg_left (by positivity))
  have hp : k ≤ (2 ^ (n+1)) * (2 ^ (n+1)) := by
    have ht := step_power (n+1)
    rw [Nat.cast_add, Nat.cast_one] at ht
    exact mul_le_mul ht (by linarith) (by positivity) (by positivity)
  rw [weight_eq, weight_eq, Nat.factorial_succ, Nat.factorial_succ n]
  push_cast
  rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ k ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk (by linarith [alpha_le_one])
    _ = k ^ 2 := Real.rpow_two _
    _ ≤ (2 ^ (n+1) * 2 ^ (n+1)) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans hk) hp _
    _ = (16 : ℝ) ^ (n+1) := by
      rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private def budget (A : ℝ) (n : ℕ) : ℝ := A ^ (n+1) * weight n

private theorem majorant {A : ℝ} (ha : ∀ x, Bound g A x) (n : ℕ) (u : ℝ) :
    |u| ^ n * ‖ghat u‖ ≤
    ((2*π)⁻¹ * (4 * (budget A n + budget A (n+2)))) * (1+u^2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u^2)]
  unfold budget
  rw [mul_add, mul_one, mul_right_comm (|u| ^ n), ← sq_abs u, ← pow_add]
  rw [mul_add 4, mul_add (2*π)⁻¹]
  exact add_le_add (ghat_bound ha n u) (ghat_bound ha (n+2) u)

theorem integrable_fourier_moment (n : ℕ) :
    Integrable (fun u => |u| ^ n * ‖ghat u‖) := by
  obtain ⟨_,A,_,ha⟩ := controlled_g
  have hc : Continuous (fun u => |u| ^ n * ‖ghat u‖) :=
    (continuous_abs.pow _).mul continuous_ghat.norm
  refine (integrable_inv_one_add_sq.const_mul
    ((2*π)⁻¹ * (4 * (budget A n + budget A (n+2))))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall ?_)
  intro u
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |u| ^ n * ‖ghat u‖)]
  exact majorant ha n u

private theorem moment_bound {A : ℝ} (ha : ∀ x, Bound g A x) (n : ℕ) :
    (∫ u, |u| ^ n * ‖ghat u‖) ≤ 2 * (budget A n + budget A (n+2)) := by
  have hp := Real.pi_pos
  refine (integral_mono (integrable_fourier_moment n)
    (integrable_inv_one_add_sq.const_mul
    ((2*π)⁻¹ * (4 * (budget A n + budget A (n+2))))) (majorant ha n)).trans ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  exact le_of_eq (by field_simp; ring)

private theorem absorb_shift {A : ℝ} (ha : 1 ≤ A) (n : ℕ) :
    2 * (budget A n + budget A (n+2)) ≤ (64 * A^3) ^ (n+1) * weight n := by
  have ha' := zero_lt_one.trans_le ha
  have hw := weight_pos n
  let B := 16 * A^3
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have step : budget A (n+2) ≤ B ^ (n+1) * weight n := by
    calc
      _ ≤ A ^ (n+2+1) * (16 ^ (n+1) * weight n) :=
        mul_le_mul_of_nonneg_left (shift_weight n) (by positivity)
      _ = 16 ^ (n+1) * A ^ (n+2+1) * weight n := by ring
      _ ≤ 16 ^ (n+1) * A ^ (3*(n+1)) * weight n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (by positivity)) hw.le
      _ = _ := by unfold B; rw [pow_mul, mul_pow]
  have hab : A ≤ B :=
    (le_self_pow₀ ha (by decide : (3 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have first : budget A n ≤ B ^ (n+1) * weight n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha'.le hab _) hw.le
  have sum := mul_le_mul_of_nonneg_left (add_le_add first step)
    (show (0 : ℝ) ≤ 2 by norm_num)
  refine sum.trans ?_
  rw [← two_mul, ← mul_assoc, show (64 : ℝ) * A^3 = 4 * B by unfold B; ring,
    mul_pow 4, mul_assoc (4 ^ (n+1) : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (by norm_num; exact le_self_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (Nat.succ_ne_zero n))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hw.le)

/-- The exact angular-frequency Fourier moment bound with the Taylor factorial. -/
theorem fourier_moments :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun u => |u| ^ n * ‖ghat u‖) ∧
      (∫ u, |u| ^ n * ‖ghat u‖) / (n ! : ℝ) ≤ C ^ (n+1) * (n ! : ℝ) ^ alpha := by
  obtain ⟨_,A,ha,h⟩ := controlled_g
  refine ⟨64*A^3, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha), ?_⟩
  intro n
  refine ⟨integrable_fourier_moment n, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n ! : ℝ))]
  refine (moment_bound h n).trans ((absorb_shift ha n).trans_eq ?_)
  unfold weight
  ring

/-- The transform in angular coordinates of every derivative is integrable.
This rules out the zero-valued nonintegrable branch of the Bochner integral. -/
theorem integrable_density_deriv (n : ℕ) :
    Integrable (density (iteratedDeriv n G)) := by
  have hc : Continuous (density (iteratedDeriv n G)) := by
    rw [funext (density_deriv n)]
    exact (continuous_const.mul Complex.continuous_ofReal |>.pow _).mul continuous_ghat
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [ghat_power]
  exact integrable_fourier_moment n

theorem integrable_fourier_deriv (n : ℕ) : Integrable (𝓕 (iteratedDeriv n G)) := by
  apply (integrable_comp_div_iff _ two_pi_pos.ne').mp
  have h := (integrable_density_deriv n).smul (2 * π)
  simpa only [Pi.smul_def, density, smul_inv_smul₀ two_pi_pos.ne'] using h

/-- Angular frequency conversion, including the Jacobian. -/
theorem density_inverse (H : ℝ → ℂ) (x : ℝ) :
    (∫ u : ℝ, density H u * Complex.exp (Complex.I * u * x)) = 𝓕⁻ (𝓕 H) x := by
  let a := 2 * π
  let K := fun t : ℝ => Complex.exp (↑(2 * π * inner ℝ t x) * Complex.I) • 𝓕 H t
  have he (u : ℝ) :
      density H u * Complex.exp (Complex.I * u * x) = a⁻¹ • K (u / a) := by
    have hx : 2 * π * inner ℝ (u / a) x = u*x := by
      rw [RCLike.inner_apply', starRingEnd_apply, star_trivial, ← mul_assoc,
        show 2 * π = a by rfl, mul_div_cancel₀ _ two_pi_pos.ne']
    unfold density K
    rw [smul_mul_assoc, hx, smul_eq_mul, Complex.ofReal_mul,
      mul_comm (𝓕 H _), mul_comm _ Complex.I, ← mul_assoc]
  simp_rw [he]
  rw [integral_smul, Measure.integral_comp_div K, abs_of_pos two_pi_pos,
    inv_smul_smul₀ two_pi_pos.ne', fourierIntegralInv_eq']

theorem integrable_derivative_integrand (n : ℕ) (x : ℝ) :
    Integrable (fun u : ℝ => (Complex.I * u) ^ n * ghat u *
      Complex.exp (Complex.I * u * x)) := by
  have hc : Continuous (fun u : ℝ => (Complex.I * u) ^ n * ghat u *
      Complex.exp (Complex.I * u * x)) := by
    have hh := continuous_ghat
    fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  have he (u : ℝ) : ‖Complex.exp (Complex.I * u * x)‖ = 1 := by
    rw [mul_assoc, mul_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    he, one_mul, mul_one]
  exact integrable_fourier_moment n

/-- The derivative identities include the value at x = 0 used in the
all-identity slot cancellation. -/
theorem derivative_integral (n : ℕ) (x : ℝ) :
    (∫ u : ℝ, (Complex.I * u) ^ n * ghat u * Complex.exp (Complex.I * u * x)) =
      ((iteratedDeriv n g x : ℝ) : ℂ) := by
  simp_rw [← density_deriv]
  rw [density_inverse,
    (smooth_G.continuous_iteratedDeriv n (nat_le_infty _)).fourier_inversion
      (integrable_deriv_G n) (integrable_fourier_deriv n), deriv_G]

theorem filter_inversion (x : ℝ) :
    (∫ u : ℝ, ghat u * Complex.exp (Complex.I * u * x)) = (g x : ℂ) := by
  simpa using derivative_integral 0 x

theorem identity_cancellation (n : ℕ) :
    (∫ u : ℝ, (Complex.I * u) ^ n * ghat u) + (if n = 1 then (1 : ℂ) else 0) = 0 := by
  have h := derivative_integral n 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h, show g = f - id from rfl, iteratedDeriv_sub
    (smooth_f.of_le (nat_le_infty _)).contDiffAt contDiffAt_id, f_flat]
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 =>
    rw [iteratedDeriv_succ', deriv_id', iteratedDeriv_succ', deriv_const',
      show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iterated_zero, Pi.zero_apply]
    simp

end Fast.Gevrey
