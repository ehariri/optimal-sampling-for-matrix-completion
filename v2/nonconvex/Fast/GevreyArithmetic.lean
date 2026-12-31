import Fast.GevreyCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite scalar approximation at the prescribed polynomial precision

The cutoff power in the exponential and the Taylor degree match the
small-core routine. All estimates hold for any integer L with n ≤ 2^L.
-/

open scoped Nat
noncomputable section
namespace Fast.Gevrey

def expPoly (j : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range j, (-x)^k / (k ! : ℝ)

private theorem exp_poly_est {j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ j/20) :
    |Real.exp (-x) - expPoly j x| ≤ x^j / (j ! : ℝ) * 2 := by
  have ht : ‖((-x : ℝ) : ℂ)‖ / ↑j.succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx,
      div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hb := Complex.exp_bound' ht
  have he : (((Real.exp (-x) - expPoly j x) : ℝ) : ℂ) =
      Complex.exp ((-x : ℝ) : ℂ) -
        ∑ k ∈ Finset.range j, ((-x : ℝ) : ℂ)^k / (k ! : ℂ) := by
    unfold expPoly
    push_cast
    rfl
  rw [← he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hx] at hb
  exact hb

private theorem exp_poly_decay {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ j / 20) :
    |Real.exp (-x) - expPoly j x| ≤ ((2 : ℝ)^j)⁻¹ := by
  have hb : x^j / (j ! : ℝ) ≤ (1/4 : ℝ)^j := by
    have he : Real.exp 1 ≤ 5 := by linarith [Real.exp_one_lt_d9]
    have hs := Real.pow_div_factorial_le_exp j (by positivity) j
    have hs' : (j : ℝ)^j / (j ! : ℝ) ≤ 5^j := by
      refine hs.trans ?_
      rw [show (j : ℝ) = j * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he _
    calc
      _ ≤ ((j : ℝ)/20)^j / (j ! : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hu _) (by positivity)
      _ = ((j : ℝ)^j / (j ! : ℝ)) / 20^j := by rw [div_pow, div_right_comm]
      _ ≤ (5 : ℝ)^j / 20^j := div_le_div_of_nonneg_right hs' (by positivity)
      _ = _ := by rw [← div_pow]; norm_num
  apply (exp_poly_est hx hu).trans
  have ht : (2 : ℝ) ≤ 2^j := le_self_pow₀ (by norm_num) (by omega)
  refine (mul_le_mul hb ht (by norm_num) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← inv_pow]
  norm_num

def approxExp (L : ℕ) (x : ℝ) :=
  if 200 * (L : ℝ) < x then 0 else expPoly (4000*L+1) x

theorem approxExp_error (L : ℕ) {n : ℝ} (hn : 0 < n) (hnL : n ≤ 2 ^ L)
    {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - approxExp L x| ≤ (n ^ 200)⁻¹ := by
  have h : n ^ 200 ≤ (2 : ℝ) ^ (200*L) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ hn.le hnL _
  unfold approxExp
  split
  · next hu =>
    rw [sub_zero, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      inv_le_inv₀ (by positivity) (by positivity)]
    refine h.trans ?_
    have hs : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) hs (200*L)).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith
  · next hu =>
    have hj : x ≤ ((4000*L+1 : ℕ) : ℝ) /20 := by push_cast; linarith
    apply (exp_poly_decay (by omega) hx hj).trans
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))

def approxB (L : ℕ) (x : ℝ) :=
  if 0 < x then approxExp L (x⁻¹ ^ 1000) else 0

theorem approxB_error (L : ℕ) {n : ℝ} (hn : 0 < n) (hnL : n ≤ 2 ^ L)
    (x : ℝ) : |b x - approxB L x| ≤ (n ^ 200)⁻¹ := by
  unfold b bump approxB
  split
  · exact approxExp_error L hn hnL (by positivity)
  · simp only [sub_self, abs_zero]; positivity

def approxDen (L : ℕ) (s : ℝ) := approxB L (2*s) + approxB L (2-2*s)
def approxPsi (L : ℕ) (s : ℝ) := approxB L (2*s) / approxDen L s

theorem approxDen_error (L : ℕ) {n : ℝ} (hn : 0 < n) (hnL : n ≤ 2 ^ L) (s : ℝ) :
    |denominator s - approxDen L s| ≤ 2 * (n ^ 200)⁻¹ := by
  rw [denominator, approxDen, add_sub_add_comm, two_mul (n^200)⁻¹]
  exact (abs_add_le _ _).trans (add_le_add (approxB_error L hn hnL _) (approxB_error L hn hnL _))

private theorem small_error {n : ℝ} (hn : 2 ≤ n) :
    (n ^ 200)⁻¹ ≤ 1/24 := by
  have hp : 0 < n := by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hb : 2 ^ 5 ≤ n ^ 200 :=
    (pow_le_pow_left₀ (by norm_num) hn 5).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  linarith

theorem approxDen_lower (L : ℕ) {n : ℝ} (hn : 2 ≤ n) (hnL : n ≤ 2 ^ L) (s : ℝ) :
    1/4 ≤ approxDen L s := by
  have hp : 0 < n := by linarith
  have hb : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have he := (abs_le.mp (approxDen_error L hp hnL s)).2
  linarith [denominator_lower s, small_error hn]

theorem approxPsi_error (L : ℕ) {n : ℝ} (hn : 2 ≤ n) (hnL : n ≤ 2 ^ L) (s : ℝ) :
    |ψ s - approxPsi L s| ≤ 12 * (n ^ 200)⁻¹ := by
  have hp : 0 < n := by linarith
  have hd := approxDen_lower L hn hnL s
  have hd0 : 0 < approxDen L s := by linarith
  have he : (ψ s - approxPsi L s) * approxDen L s =
      ψ s * (approxDen L s - denominator s) + (b (2*s) - approxB L (2*s)) := by
    rw [sub_mul, approxPsi, div_mul_cancel₀ _ hd0.ne', mul_sub, ψ,
      div_mul_cancel₀ _ (denominator_pos _).ne']
    ring
  have h₁ : |ψ s| ≤ 1 := by rw [abs_of_nonneg (psi_unit s).1]; exact (psi_unit s).2
  have h₂ : |approxDen L s - denominator s| ≤ 2 * (n ^ 200)⁻¹ := by
    rw [abs_sub_comm]; exact approxDen_error L hp hnL s
  have hb : |ψ s - approxPsi L s| * approxDen L s ≤ 3 * (n ^ 200)⁻¹ := by
    conv => lhs; rhs; rw [← abs_of_pos hd0]
    rw [← abs_mul, he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one)
      (approxB_error L hp hnL _)).trans ?_
    linarith
  linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (ψ s - approxPsi L s))]

def approxCore (L : ℕ) (z : ℝ) :=
  (1 - approxPsi L (coreArg z)) * coreScale z

/-- The small spectral routine needs absolute precision n⁻¹⁰⁰ in the
multiplier, also at arguments arbitrarily close to zero. -/
theorem approxCore_error (L : ℕ) {n : ℝ} (hn : 2 ≤ n) (hnL : n ≤ 2 ^ L) (z : ℝ) :
    |core z - approxCore L z| ≤ (n ^ 100)⁻¹ := by
  have hp : 0 < n := by linarith
  rw [core, approxCore, ← sub_mul, sub_sub_sub_cancel_left, abs_mul, abs_sub_comm,
    abs_of_pos (coreScale_bounds z).1]
  apply (mul_le_mul (approxPsi_error L hn hnL (coreArg z)) (coreScale_bounds z).2
    (coreScale_bounds z).1.le (by positivity)).trans
  have hs : 2^6 ≤ n^100 := (pow_le_pow_left₀ (by norm_num) hn 6).trans
    (pow_le_pow_right₀ (by linarith) (by norm_num))
  rw [show n^200 = n^100 * n^100 by rw [← pow_add]]
  field_simp
  linarith

end Fast.Gevrey
