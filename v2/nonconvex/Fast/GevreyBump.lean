import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Set Metric
/-!
# Sharp derivative growth of the flat exponential

The real cutoff is glued with expNegInvGlue. On a disk of radius proportional
to the positive center, its holomorphic continuation has an exponentially small
bound. The Cauchy estimate and one term of the real exponential series give
the required factorial exponent.
-/

noncomputable section
open scoped Topology ContDiff NNReal Nat

namespace Fast.Gevrey

/-- A version of the Cauchy estimate with a closed disk hypothesis. -/
theorem cauchy_estimate {F : ℂ → ℂ} {z : ℂ} {R M : ℝ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ F (closedBall z R))
    (hb : ∀ w ∈ closedBall z R, ‖F w‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ (n ! : ℝ) * (M * R⁻¹ ^ n) := by
  have hp := hd.hasFPowerSeriesOnBall (R := ⟨R, hr.le⟩) hr
  rw [iteratedDeriv_eq_iteratedFDeriv, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine ((cauchyPowerSeries F z R n).le_opNorm (fun _ => 1)).trans ?_
  simp only [norm_one, Finset.prod_const_one, mul_one]
  apply (norm_cauchyPowerSeries_le F z R n).trans
  rw [abs_of_pos hr]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_mul_le_iff₀ Real.two_pi_pos, mul_comm (2 * Real.pi) M]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => ‖F (circleMap z R t)‖) (a := 0) (b := 2 * Real.pi) (C := M)
    (fun t _ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hb _ (sphere_subset_closedBall (circleMap_mem_sphere _ hr.le _)))
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem real_restriction {F : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (ha : AnalyticAt ℂ F x) (he : f =ᶠ[𝓝 x] fun y => (F y).re) (n : ℕ) :
    iteratedDeriv n f x = (iteratedDeriv n F x).re := by
  induction n generalizing F f with
  | zero => simpa using he.eq_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih ha.deriv
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually ha.eventually_analyticAt,
        eventually_eventually_nhds.mpr he] with y hy hey
    exact (hy.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq hey).deriv

def bump (m : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x⁻¹ ^ m)) else 0

theorem bump_of_nonpos {x : ℝ} (hx : x ≤ 0) (m : ℕ) : bump m x = 0 :=
  if_neg hx.not_gt

/-- The gluing uses a factorization valid near zero. The first factor
kills the negative half-line, also for even exponents. -/
theorem smooth_bump (m : ℕ) (hm : 2 ≤ m) : ContDiff ℝ ∞ (bump m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    exact bump_of_nonpos (le_of_lt hy) _
  · have h0 : m - 1 ≠ 0 := by omega
    have h : ContDiffAt ℝ ∞
        (fun x : ℝ => expNegInvGlue x * expNegInvGlue (x ^ m / (1 - x ^ (m - 1)))) 0 := by
      have h' : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ m / (1 - x ^ (m - 1))) 0 :=
        (contDiffAt_id.pow _).div (contDiffAt_const.sub (contDiffAt_id.pow _))
          (by simp [h0])
      exact expNegInvGlue.contDiff.contDiffAt.mul
        (expNegInvGlue.contDiff.contDiffAt.comp 0 h')
    apply h.congr_of_eventuallyEq
    have hc : Continuous (fun x : ℝ => x ^ (m-1)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show (0 : ℝ) ^ (m-1) < 1 by
      simp [h0]))] with y hy
    change y ^ (m-1) < 1 at hy
    by_cases hpos : 0 < y
    · have hh := div_pos (pow_pos hpos m) (sub_pos.mpr hy)
      simp only [bump, if_pos hpos, expNegInvGlue, if_neg hpos.not_ge, if_neg hh.not_ge,
        ← Real.exp_add, inv_div, inv_pow]
      congr 1
      have hyy : y ^ (m-1) * y = y ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      field_simp
      linarith
    · rw [bump_of_nonpos (le_of_not_gt hpos), expNegInvGlue.zero_of_nonpos (le_of_not_gt hpos),
        zero_mul]
  · have h : ContDiffAt ℝ ∞ (fun y : ℝ => Real.exp (-(y⁻¹ ^ m))) x :=
      ((contDiffAt_id.inv hx.ne').pow m).neg.exp
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact if_pos hy

theorem iterated_zero (n : ℕ) : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_zero]

theorem flat_bump {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv n (bump m) x = 0 := by
  have hc := (smooth_bump m hm).continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  have he : Iio (0 : ℝ) ⊆ {z | iteratedDeriv n (bump m) z = 0} := by
    intro y hy
    have h : bump m =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
      filter_upwards [gt_mem_nhds hy] with w hw
      exact bump_of_nonpos (le_of_lt hw) _
    simp only [mem_setOf, h.iteratedDeriv_eq n, iterated_zero, Pi.zero_apply]
  exact closure_minimal he (isClosed_eq hc continuous_const)
    (show x ∈ closure (Iio (0 : ℝ)) by rwa [closure_Iio, mem_Iic])

private theorem good_disk (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → ∀ z ∈ closedBall (x : ℂ) (c * x),
      z ≠ 0 ∧ (x⁻¹ ^ m)/2 ≤ ((z⁻¹) ^ m).re := by
  have hc : ContinuousAt (fun w : ℂ => (w⁻¹ ^ m).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      ((continuousAt_id.inv₀ (by simp)).pow m)
  have ne : ∀ᶠ w : ℂ in 𝓝 1, w ≠ 0 := eventually_ne_nhds one_ne_zero
  have h : ∀ᶠ w : ℂ in 𝓝 1, w ≠ 0 ∧ 1/2 < (w⁻¹ ^ m).re :=
    ne.and (hc.eventually (lt_mem_nhds (by norm_num)))
  obtain ⟨c, hc0, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨c, hc0, ?_⟩
  intro x hx z hz
  have hxe : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hw : z / (x : ℂ) ∈ closedBall (1 : ℂ) c := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rw [div_sub_one hxe, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le,
      div_le_iff₀ hx]
    exact hz
  obtain ⟨hnz, hreal⟩ := hsmall hw
  refine ⟨fun e => hnz (by simp [e]), ?_⟩
  have hfac : z⁻¹ ^ m = ((x⁻¹ ^ m : ℝ) : ℂ) * (z / (x : ℂ))⁻¹ ^ m := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv, ← mul_pow]
    congr 1
    rw [inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ hxe]
  rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  convert mul_le_mul_of_nonneg_left hreal.le (show 0 ≤ x⁻¹ ^ m by positivity) using 1
  ring

private theorem bump_on_positive (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      ‖iteratedDeriv n (bump m) x‖ ≤
        (n ! : ℝ) * (Real.exp (-(x⁻¹ ^ m / 2)) * (c * x)⁻¹ ^ n) := by
  obtain ⟨c, hc, hs⟩ := good_disk m
  refine ⟨c, hc, ?_⟩
  intro x hx n
  let F : ℂ → ℂ := fun z => Complex.exp (-(z⁻¹ ^ m))
  have hr := mul_pos hc hx
  have hd : DifferentiableOn ℂ F (closedBall (x : ℂ) (c * x)) := by
    intro z hz
    exact (((differentiableAt_id.inv (hs x hx z hz).1).pow m).neg.cexp).differentiableWithinAt
  have he : bump m =ᶠ[𝓝 x] fun y => (F y).re := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [bump, if_pos (show 0 < y from hy), F, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [real_restriction (hd.analyticAt (closedBall_mem_nhds _ hr)) he, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  refine cauchy_estimate hr hd ?_ n
  intro z hz
  rw [show F z = _ from rfl, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
  exact neg_le_neg (hs x hx z hz).2

/-- Raising one term of the exponential series to the inverse power
avoids any asymptotic version of Stirling's formula. -/
theorem scaled_power {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-(t ^ m / 2)) * t ^ n ≤ 2 ^ n * (n ! : ℝ) ^ (m : ℝ)⁻¹ := by
  let y := t ^ m / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have ht' : (t ^ n) ^ m ≤ (2 ^ n * Real.exp y) * (n ! : ℝ) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show t ^ m = 2 * y by unfold y; ring,
      mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity : 0 < (n ! : ℝ))).mp (Real.pow_div_factorial_le_exp y hy n))
      (by positivity)
  have hr := Real.rpow_le_rpow (by positivity) ht' (by positivity : 0 ≤ (m : ℝ)⁻¹)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega),
    Real.mul_rpow (by positivity) (by positivity)] at hr
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← mul_assoc, mul_comm (Real.exp _)]
  exact hr.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp hy))
      (inv_le_one_of_one_le₀ hm')) (by positivity))

def alpha : ℝ := (1000 : ℝ)⁻¹

theorem alpha_pos : 0 < alpha := by unfold alpha; norm_num

theorem alpha_le_one : alpha ≤ 1 := by unfold alpha; norm_num

def weight (n : ℕ) : ℝ := (n ! : ℝ) * (n ! : ℝ) ^ alpha

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

@[simp] theorem weight_one : weight 1 = 1 := by simp [weight]

theorem weight_eq (n : ℕ) :
    weight n = (n ! : ℝ) ^ (1 + alpha) := by
  rw [Real.rpow_add (by positivity), Real.rpow_one]; rfl

/-- Uniform derivative growth at an individual point, also used
for multiplying by the unbounded function x ↦ x on bounded sets. -/
def Bound (f : ℝ → ℝ) (A x : ℝ) : Prop :=
  ∀ n : ℕ, ‖iteratedDeriv n f x‖ ≤ A ^ (n + 1) * weight n

def Controlled (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ x, Bound f A x

/-- This is the flat exponential appearing in the filter. -/
def b := bump 1000

theorem controlled_b : Controlled b := by
  obtain ⟨c, hc, hb⟩ := bump_on_positive 1000
  refine ⟨smooth_bump _ (by norm_num), 2*c⁻¹ + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro x n
  by_cases h : 0 < x
  · have hh : Real.exp (-(x⁻¹ ^ 1000 / 2)) * x⁻¹ ^ n ≤
        2 ^ n * (n ! : ℝ) ^ alpha := by
      simpa only [alpha, Nat.cast_ofNat] using
        scaled_power (m := 1000) (by norm_num) (t := x⁻¹) (by positivity) n
    refine (hb x h n).trans ?_
    calc
      _ = c⁻¹ ^ n * (n ! : ℝ) * (Real.exp (-(x⁻¹ ^ 1000 / 2)) * x⁻¹ ^ n) := by
        rw [mul_inv, mul_pow]; ring
      _ ≤ c⁻¹ ^ n * (n ! : ℝ) * (2 ^ n * (n ! : ℝ) ^ alpha) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2*c⁻¹)^n * weight n := by unfold weight; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by norm_num)) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by omega))) (weight_pos n).le
  · rw [show b = bump 1000 from rfl, flat_bump (by norm_num) _ (le_of_not_gt h), norm_zero]
    exact mul_nonneg (by positivity) (weight_pos n).le

end Fast.Gevrey

