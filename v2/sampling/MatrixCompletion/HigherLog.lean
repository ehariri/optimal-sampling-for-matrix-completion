import MatrixCompletion.BorLower
import MatrixCompletion.GridFloor

/-! # Logarithmic comparison for pointwise Bernoulli decoding

The projection degree is at least one eighth of the rank times the longer
side. Its factorial bound yields an exponential lower bound on the budget
for every positive success level. A Borel upper bound gives the converse
on a logarithmic scale without requiring the two exponents to coincide.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r d : ℕ} {δ R K x C : ℝ}

private theorem bern_exp_floor (hR : 0 < R) (hd : 0 ≤ δ) (hu : δ < 1)
    (dp : 0 < d) (fl : R ≤ 8*d) (nn : 0 ≤ K)
    (power : (1-δ)*(d.factorial:ℝ) ≤ K^d) :
    R/(8*Real.exp 1) * Real.exp (-(8*((-Real.log (1-δ))/R))) ≤ K := by
  have q := sub_pos.mpr hu
  have L := neg_nonneg.mpr (Real.log_nonpos q.le (sub_le_self 1 hd))
  have pd : 0 < (d:ℝ) := by positivity
  have dim : (-Real.log (1-δ))/d ≤ 8*((-Real.log (1-δ))/R) := by
    rw [← mul_div_assoc,div_le_div_iff₀ pd hR]
    linarith only [mul_le_mul_of_nonneg_left fl L]
  calc
    _ ≤ ((d:ℝ)/Real.exp 1)*(1-δ)^((d:ℝ)⁻¹) := by
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
      · rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
        linarith only [mul_le_mul_of_nonneg_right fl (Real.exp_pos 1).le]
      · rw [Real.rpow_def_of_pos q,Real.exp_le_exp,← div_eq_mul_inv]
        rw [neg_div] at dim
        linarith only [dim]
    _ ≤ K := by
      apply le_of_pow_le_pow_left₀ dp.ne' nn
      rw [mul_pow,Real.rpow_inv_natCast_pow q.le dp.ne',mul_comm,div_pow]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ q.le) power
      rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
      exact (div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp d pd.le d)

/-- A pointwise budget bound valid for all positive success levels. -/
theorem higher_log_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ < 1) :
    ((r:ℝ)*n)/(8*Real.exp 1) * Real.exp (-(8*((-Real.log (1-δ))/((r:ℝ)*n)))) ≤
      budget .bernoulli n m r δ := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  obtain ⟨d,dp,fit,⟨c,hc,bd⟩,small⟩ := projection_degree rp hrm hmn
  have fl : (r:ℝ)*n ≤ 8*d := by
    rw [mul_comm (r:ℝ)]
    exact_mod_cast projection_floor_eight hr hrm hmn hc bd
  have ok := (bern_minimum rp hrm hmn hd hu.le).1
  obtain ⟨G⟩ := geometry rp hrm hmn
  have hz := flat_realized np (rp.trans_le hrm) (G.family 1)
  obtain ⟨p,hp,_,cost,_⟩ := (bern_iff_cuts hu.le).mp ok _ hz ∅ (by simp [InProfile])
  exact bern_exp_floor (by positivity) hd hu dp fl ((sum_nonneg fun e _ => hp e).trans cost)
    (bern_power_lower dp fit (small _ (by omega)) ok)


private theorem bern_log_estimate (hR : 0 < R) (hx : 1 ≤ x) (hC : 1 ≤ C)
    (lower : R/(8*Real.exp 1) * Real.exp (-(8*x)) ≤ K)
    (upper : K ≤ C*R*Real.exp (-(x/2))) :
    x/(2*C) ≤ Real.log (1+R/K) ∧ Real.log (1+R/K) ≤ 32*x := by
  have cp := zero_lt_one.trans_le hC
  have kp : 0 < K := lt_of_lt_of_le (by positivity) lower
  constructor
  · have cmp : Real.exp (x/2)/C ≤ R/K := by
      rw [div_le_div_iff₀ cp kp]
      rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at upper
      linarith only [upper]
    have inv : 0 ≤ C⁻¹ := by positivity
    have inv' : 0 ≤ 1-C⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hC)
    have convex := convexOn_exp.2 (Set.mem_univ (x/2)) (Set.mem_univ 0)
      inv inv' (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at convex
    rw [Real.le_log_iff_exp_le (by positivity),show x/(2*C)=C⁻¹*(x/2) by ring]
    rw [div_eq_mul_inv] at cmp
    linarith only [convex,cmp,inv]
  · have cmp : R/K ≤ 8*Real.exp 1 * Real.exp (8*x) := by
      rw [div_le_iff₀ kp]
      rw [Real.exp_neg,← div_eq_mul_inv] at lower
      field_simp at lower
      linarith only [lower]
    have inc : 1 ≤ Real.exp (8*x) := Real.one_le_exp_iff.mpr (by linarith only [hx])
    have cmp' : 1+R/K ≤ (1+8*Real.exp 1) * Real.exp (8*x) := by
      linarith only [cmp,inc]
    have lg := Real.log_le_log (by positivity) cmp'
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at lg
    have est := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+8*Real.exp 1)
    linarith only [lg,est,hx,Real.exp_one_lt_d9]


/-- Uniform comparison at rare success for pointwise decoders, using
any upper bound with the Borel dimension and the displayed constant. -/
theorem higher_log (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -Real.log (1-δ))
    (up : budget .bernoulli n m r δ ≤
      4096 * Real.exp 34 * ((r:ℝ)*n) * (1-δ)^((scoreDimension n m r : ℝ)⁻¹)) :
    ((-Real.log (1-δ))/((r:ℝ)*n))/(8192*Real.exp 34) ≤
      Real.log (1+((r:ℝ)*n)/budget .bernoulli n m r δ) ∧
    Real.log (1+((r:ℝ)*n)/budget .bernoulli n m r δ) ≤
      32*((-Real.log (1-δ))/((r:ℝ)*n)) := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  have hR : 0 < (r:ℝ)*n := by positivity
  have dim : (scoreDimension n m r:ℝ) ≤ 2*((r:ℝ)*n) := by
    rw [mul_comm (r:ℝ)]
    exact_mod_cast (scoreDimension_le hrm hmn).trans
      ((bor_cross_size hrm hmn).trans (min_le_right _ _))
  have pos : 0 < (scoreDimension n m r:ℝ) := by
    exact_mod_cast scoreDimension_pos n m rp
  have C : 1 ≤ 4096 * Real.exp 34 := by
    linarith only [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 34)]
  rw [show 8192*Real.exp 34 = 2*(4096*Real.exp 34) by ring]
  refine bern_log_estimate hR ((one_le_div hR).mpr rare) C
    (higher_log_lower hr hrm hmn hd hu) (up.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos (sub_pos.mpr hu),Real.exp_le_exp,← div_eq_mul_inv]
  have cmp := div_le_div_of_nonneg_left (hR.le.trans rare) pos dim
  rw [neg_div,neg_div] at cmp
  refine (neg_le_neg_iff.mp cmp).trans_eq ?_
  ring

end
end MatrixCompletion.Nonadaptive

