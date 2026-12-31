import Fast.LowerProbVariance

/-!
# The rectangular coupon scale

Write N for the longer dimension and s for the shorter dimension.
Capping μr at s in the frame construction still gives the required
omission bound when the budget is capped at a fraction of the matrix.
-/

open Finset MatrixCompletion MatrixCompletion.Minimax Filter Topology
noncomputable section
namespace Fast.LowerBound

/-- The lower-bound budget applies to the exact number of distinct
entries or to the expected number under Bernoulli sampling. -/
def budget (n m r : ℕ) (μ : ℝ) : ℝ :=
  (1/128) * min ((n:ℝ)*m)
    (μ * r * (max n m : ℕ) * Real.log (2 * (max n m : ℕ)))

def bound (N : ℕ) : ℝ := 48 / ((2:ℝ)*N)^(7/8:ℝ)

theorem bound_tendsto : Tendsto bound atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (2:ℝ)*N) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).comp h)

namespace Law
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} {m : ℕ}

def Lower (P : Law I) (b : ℝ) : Prop :=
  ∀ B : Finset I, 4*B.card ≤ Fintype.card I →
    Real.exp (-(4*b*B.card / Fintype.card I : ℝ)) ≤ P.miss B

theorem lower_uniform (hn : 0 < Fintype.card I) (hm : 2*m ≤ Fintype.card I) :
    (uniform I (show m ≤ Fintype.card I by omega)).Lower m := by
  intro B hb
  rw [miss_uniform]
  exact ratio_lower hn hm hb

theorem lower_bern (hn : 0 < Fintype.card I) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : p ≤ 1/2) : (bern I hp hp').Lower (p * Fintype.card I) := by
  intro B _
  rw [miss_bern]
  have he : -(4*(p*Fintype.card I)*B.card/Fintype.card I : ℝ) =
      B.card * (-(4*p)) := by field_simp
  rw [he,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le (le_trans ?_ (exp_floor hp hs)) _
  exact Real.exp_le_exp.mpr (by linarith only [hp])

end Law

variable {n m r : ℕ} {μ b : ℝ}

theorem population (n m : ℕ) :
    Fintype.card (Entry n m) = n*m := by simp [Entry]

theorem area (n m : ℕ) :
    (n:ℝ)*m = ((max n m:ℕ):ℝ) * (min n m:ℕ) := by
  rcases le_total m n with h|h
  · rw [max_eq_left h,min_eq_right h]
  · rw [max_eq_right h,min_eq_left h,mul_comm]

theorem budget_small (n m r : ℕ) (μ : ℝ) : budget n m r μ ≤ (n:ℝ)*m / 128 := by
  unfold budget
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 1/128)).trans_eq
    (by ring)

private theorem log_ge (N : ℝ) (hN : 16 ≤ N) : 1 ≤ Real.log (2*N) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) (by linarith : 2*2 ≤ 2*N)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith only [h,Real.log_two_gt_d9]

private theorem cap_rate {N s a : ℝ} (hN : 16 ≤ N) (hs : 0 ≤ s)
    (hb : b ≤ 1/128 * min (N*s) (a*N*Real.log (2*N))) :
    b ≤ min a s * N * Real.log (2*N) / 128 := by
  rcases le_total a s with h|h
  · rw [min_eq_left h]
    have : min (N*s) (a*N*Real.log (2*N)) ≤ a*N*Real.log (2*N) := min_le_right _ _
    linarith only [hb,this]
  · rw [min_eq_right h]
    have h₁ : min (N*s) (a*N*Real.log (2*N)) ≤ N*s := min_le_left _ _
    have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ s*N) (log_ge N hN)
    linarith only [hb,h₁,h₂]

private theorem size_and_cost {N s a d : ℝ} (hN : 16 ≤ N) (hs : 1 ≤ s)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbudget : b ≤ 1/128 * min (N*s) (a*N*Real.log (2*N)))
    (hsize : d ≤ 4*s / min a s) :
    4*d ≤ N*s ∧ 4*b*d/(N*s) ≤ Real.log (2*N)/8 := by
  have hc : 1 ≤ min a s := le_min ha hs
  have hc' : 0 < min a s := zero_lt_one.trans_le hc
  have hscale := cap_rate hN (by linarith only [hs]) hbudget
  constructor
  · have hd' := hsize.trans (div_le_self (by positivity) hc)
    linarith only [hd',mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ s)]
  · calc
      _ ≤ 4*(min a s*N*Real.log (2*N)/128)*(4*s/min a s)/(N*s) :=
        div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hscale (by norm_num)) hsize hd
          (mul_nonneg (by norm_num) (hb.trans hscale))) (by positivity)
      _ = _ := by field_simp; ring

theorem miss_lower (F : HiddenFamily n m r μ) (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    {P : Law (Entry n m)} (hl : P.Lower b) (hb : 0 ≤ b) (hs : b ≤ budget n m r μ)
    (i : Fin F.k) :
    Real.exp (-(Real.log (2 * (max n m : ℕ))/8)) ≤ P.miss (F.cells i) := by
  have hN : (16:ℝ) ≤ (max n m : ℕ) := by exact_mod_cast hn
  have hsmall : (1:ℝ) ≤ (min n m : ℕ) := by
    exact_mod_cast (hr.trans (le_min hrn hrm))
  have ha := one_le_mul_of_one_le_of_one_le hμ (show (1:ℝ) ≤ r by exact_mod_cast hr)
  rw [budget, area] at hs
  obtain ⟨hd,hcost⟩ := size_and_cost hN hsmall ha hb (Nat.cast_nonneg _) hs (F.size i)
  rw [← area] at hd hcost
  refine le_trans ?_ (hl (F.cells i) (by rw [population]; exact_mod_cast hd))
  rw [Real.exp_le_exp,neg_le_neg_iff,population,Nat.cast_mul]
  exact hcost

theorem mean_lower (F : HiddenFamily n m r μ) (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    {P : Law (Entry n m)} (hl : P.Lower b) (hb : 0 ≤ b) (hs : b ≤ budget n m r μ) :
    ((2:ℝ)*(max n m:ℕ))^(7/8:ℝ) / 8 ≤ P.mean F.cells := by
  let N := ((max n m:ℕ):ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast (show 0 < max n m by omega)
  have hm : N ≤ 4 * (F.k:ℝ) := by unfold N; exact_mod_cast F.many
  let q := Real.exp (-(Real.log (2*N)/8))
  calc
    _ = N/4 * q := by
      change (2*N)^(7/8:ℝ) / 8 = _
      rw [Real.rpow_def_of_pos (by positivity),
        show Real.log (2*N) * (7/8) = Real.log (2*N) + -(Real.log (2*N)/8) by ring,
        Real.exp_add, Real.exp_log (by positivity)]
      unfold q; ring
    _ ≤ F.k * q := mul_le_mul_of_nonneg_right (by linarith only [hm]) (Real.exp_pos _).le
    _ = ∑ _ : Fin F.k, q := by simp
    _ ≤ _ := sum_le_sum fun i _ => miss_lower F hn hr hrn hrm hμ hl hb hs i

end Fast.LowerBound
