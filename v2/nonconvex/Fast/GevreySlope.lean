import Fast.GevreyFourier

/-!
# Scalar divided differences for a moving cutoff

The line-segment formula is continuous through repeated eigenvalues.
Its dependence on its first argument is Lipschitz with a constant
proportional to the inverse cutoff scale.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff Nat
noncomputable section
namespace Fast.Gevrey

theorem scalar_derivative_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ x, ‖deriv f x‖ ≤ C) ∧
      ∀ x y, ‖deriv f x - deriv f y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨hc,A,ha,hg⟩ := controlled_g
  have had := zero_lt_one.trans_le ha
  have h₂ := weight_pos 2
  have hd : Differentiable ℝ g := hc.differentiable (nat_le_infty 1)
  have he (x : ℝ) : deriv f x = deriv g x + 1 := by
    rw [show f = g + id by funext x; simp [g], deriv_add (hd _) differentiableAt_id,
      deriv_id]
  let D := A^(2+1) * weight 2
  have hD : 0 ≤ D := mul_nonneg (by positivity) h₂.le
  refine ⟨1 + A^2 + D, by linarith [sq_nonneg A], ?_, ?_⟩
  · intro x
    rw [he]
    have hb : ‖deriv g x‖ ≤ A^2 := by simpa using hg x 1
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  · intro x y
    rw [he, he y, add_sub_add_right_eq_sub]
    have hdc : Differentiable ℝ (deriv g) := by
      simpa only [iteratedDeriv_one] using hc.differentiable_iteratedDeriv 1
        (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _))
    have hb (z : ℝ) : ‖deriv (deriv g) z‖ ≤ D := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hg z 2
    exact ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hdc z) (fun z _ => hb z) (mem_univ y) (mem_univ x)).trans
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A]) (norm_nonneg _))

def secant (x y : ℝ) :=
  ∫ t : ℝ in (0 : ℝ)..1, deriv f (y + t * (x-y))

private theorem line_continuous (x y : ℝ) :
    Continuous (fun t : ℝ => deriv f (y + t * (x-y))) := by
  have hd : Continuous (deriv f) := by
    simpa using smooth_f.continuous_iteratedDeriv 1 (nat_le_infty _)
  exact hd.comp (continuous_const.add (continuous_id.mul continuous_const))

theorem secant_mul (x y : ℝ) : secant x y * (x-y) = f x - f y := by
  let h := fun t : ℝ => y + t * (x-y)
  have hder (t : ℝ) : HasDerivAt h (x-y) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-y)).const_add y
  have hf := smooth_f.differentiable (nat_le_infty 1)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := f ∘ h) (f' := fun t => deriv f (h t) * (x-y))
    (fun t _ => (hf (h t)).hasDerivAt.comp t (hder t))
    (((line_continuous x y).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at ht
  simpa only [secant, h, Function.comp_apply, one_mul, zero_mul, add_zero,
    add_sub_cancel] using ht

theorem secant_self (x : ℝ) : secant x x = deriv f x := by simp [secant]

theorem secant_low {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    secant x y = 0 := by
  by_cases h : x = y
  · subst y
    have he : f =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with w hw
      exact f_zero (le_of_lt hw)
    rw [secant_self, he.deriv_eq, deriv_zero, Pi.zero_apply]
  · have he := secant_mul x y
    rw [f_zero hx.le, f_zero hy.le, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

theorem secant_bound {C : ℝ} (hb : ∀ x, ‖deriv f x‖ ≤ C) (x y : ℝ) :
    |secant x y| ≤ C := by
  unfold secant
  rw [← Real.norm_eq_abs]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => deriv f (y + t*(x-y))) (fun _ _ => hb _)

theorem secant_move {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x y, ‖deriv f x - deriv f y‖ ≤ C * ‖x-y‖) (x y z : ℝ) :
    |secant x y - secant z y| ≤ C * |x-z| := by
  unfold secant
  rw [← intervalIntegral.integral_sub ((line_continuous _ _).intervalIntegrable _ _)
    ((line_continuous _ _).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have h (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖deriv f (y+t*(x-y)) - deriv f (y+t*(z-y))‖ ≤ C * |x-z| := by
    rw [uIoc_of_le zero_le_one] at ht
    apply (hb _ _).trans
    apply mul_le_mul_of_nonneg_left _ hc
    rw [show y+t*(x-y) - (y+t*(z-y)) = t*(x-z) by ring, Real.norm_eq_abs,
      abs_mul, abs_of_pos ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => deriv f (y+t*(x-y)) - deriv f (y+t*(z-y))) h

/-- The response and divided difference at physical scale a. -/
def response (a x : ℝ) := a * f (x/a)
def kernel (a x y : ℝ) := secant (x/a) (y/a)

theorem kernel_mul {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    kernel a x y * (x-y) = response a x - response a y := by
  unfold kernel response
  rw [← mul_sub, ← secant_mul, ← sub_div]
  field_simp

theorem kernel_low {a x y : ℝ} (ha : 0 < a) (hx : |x| < a/4) (hy : |y| < a/4) :
    kernel a x y = 0 := by
  apply secant_low
  · rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]; linarith
  · rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]; linarith

theorem kernel_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 < a →
      (∀ x y, |kernel a x y| ≤ C) ∧
      ∀ x y z, |kernel a x y - kernel a z y| ≤ (C / a) * |x-z| := by
  obtain ⟨C,hc,hb,hl⟩ := scalar_derivative_bounds
  refine ⟨C,hc,fun a ha => ⟨fun x y => secant_bound hb _ _, ?_⟩⟩
  intro x y z
  apply (secant_move (zero_le_one.trans hc) hl (x/a) (y/a) (z/a)).trans
  rw [← sub_div, abs_div, abs_of_pos ha, div_mul_eq_mul_div, mul_div_assoc]

end Fast.Gevrey

