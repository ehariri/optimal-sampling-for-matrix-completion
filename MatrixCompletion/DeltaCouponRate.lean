import MatrixCompletion.DeltaOne

/-! # Comparing the two obstructions to rank-one recovery from iid draws -/

namespace MatrixCompletion.Nonadaptive
noncomputable section

/-- The number of draws needed to reduce the expected missing-sign count
to the desired logarithmic success scale, with at least one draw for scale. -/
def oneDrawRate (h : ℕ) (δ : ℝ) : ℝ :=
  max 1 ((h:ℝ) * Real.log ((h:ℝ) * Real.log 2 / (-Real.log (1-δ))))

private theorem sparse_success {h k u : ℝ} (hp : 0 < h) (hk : 0 ≤ k)
    (hu : 0 < u) (large : h/16 ≤ u) (signs : h * Real.log 2 - u ≤ k * Real.log 2) :
    h * Real.log (h * Real.log 2 / u) ≤ 16*k := by
  have lg := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have top : h/u ≤ 16 := (div_le_iff₀ hu).mpr (by linarith only [large])
  calc
    _ ≤ h * (h * Real.log 2 / u - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le
    _ = h/u * (h * Real.log 2 - u) := by field_simp
    _ ≤ h/u * k := mul_le_mul_of_nonneg_left
      (signs.trans (mul_le_of_le_one_right hk (by linarith only [Real.log_two_lt_d9])))
      (by positivity)
    _ ≤ 16*k := mul_le_mul_of_nonneg_right top hk

private theorem frequent_success {n h u : ℝ} {k : ℕ} (hn : 2 ≤ n)
    (hp : 0 < h) (size : h ≤ 2*n) (hu : 0 < u) (small : u ≤ h/16)
    (rows : n/2 * (1 - 1/n)^k ≤ u) :
    h * Real.log (h * Real.log 2 / u) ≤ 16*k := by
  have np : 0 < n := by linarith
  have inv : 1/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn
  have pos : 0 < 1-1/n := by linarith only [inv]
  have lg : -(2/n) ≤ Real.log (1-1/n) := by
    have bound : (1-1/n)⁻¹ ≤ 1+2*(1/n) := (inv_le_iff_one_le_mul₀ pos).mpr
      (by nlinarith only [mul_nonneg (show 0 ≤ 1/n by positivity) (show 0 ≤ 1-2*(1/n) by linarith only [inv])])
    rw [show 2/n = 2*(1/n) by ring]
    linarith only [bound,Real.one_sub_inv_le_log_of_pos pos]
  have prob := (le_div_iff₀ (by positivity : 0 < n/2)).mpr
    (show (1 - 1/n)^k * (n/2) ≤ u by rwa [mul_comm])
  have coupon : Real.log (n/2/u) ≤ k*(2/n) := by
    have hlog := Real.log_le_log (pow_pos pos k) prob
    rw [Real.log_pow, ← inv_div (n/2) u, Real.log_inv] at hlog
    linarith only [hlog, mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) k)]
  have lg2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ratio : h*Real.log 2/u ≤ (n/2/u)^2 := by
    have four : 4 ≤ n/2/u := (le_div_iff₀ hu).mpr (by linarith only [small,size])
    calc
      _ ≤ h/u := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hp.le (by linarith only [Real.log_two_lt_d9])) hu.le
      _ ≤ 4 * (n/2/u) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [size]) hu.le
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right four (by positivity)
  have bound := Real.log_le_log (by positivity) ratio
  rw [Real.log_pow, Nat.cast_ofNat] at bound
  calc
    _ ≤ h * (2 * (k * (2/n))) := mul_le_mul_of_nonneg_left
      (bound.trans (mul_le_mul_of_nonneg_left coupon (by norm_num))) hp.le
    _ ≤ 2*n * (2 * (k * (2/n))) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = 8*k := by field_simp; ring
    _ ≤ _ := by linarith only [Nat.cast_nonneg (α:=ℝ) k]

variable {n m h k : ℕ} {δ : ℝ}

/-- Counting distinguishable signs controls the very small success regime.
Otherwise the missed-row bound supplies the logarithmic dependence. -/
theorem oneDrawRate_lower (hm : 0 < m) (hmn : m ≤ n) (hn : 1 < n)
    (hd : 0 < δ) (hu : δ < 1)
    (bits : 1-δ ≤ bitSuccess (n+m-1) k)
    (miss : 1-δ ≤ Real.exp (-(n:ℝ)/2 * (1-1/(n:ℝ))^k)) :
    oneDrawRate (n+m-1) δ ≤ 16*k := by
  let h := n+m-1
  let u := -Real.log (1-δ)
  have q : 0 < 1-δ := sub_pos.mpr hu
  have up : 0 < u := neg_pos.mpr (Real.log_neg q (by linarith))
  have hp : (0:ℝ) < h := by unfold h; exact_mod_cast (show 0 < n+m-1 by omega)
  have k0 : k ≠ 0 := by
    intro eq
    rw [bitSuccess, if_pos eq] at bits
    exact q.not_ge bits
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  refine max_le (by linarith only [kp]) ?_
  rcases le_total ((h:ℝ)/16) u with large|small
  · rw [bitSuccess, if_neg k0] at bits
    have log := Real.log_le_log q (le_trans bits (min_le_right _ _))
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,Real.log_pow] at log
    apply sparse_success hp (Nat.cast_nonneg _) up large
    unfold h u
    linarith only [log]
  · have d : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have size : (h:ℝ) ≤ 2*n := by unfold h; exact_mod_cast (show n+m-1 ≤ 2*n by omega)
    have log := Real.log_le_log q miss
    rw [Real.log_exp] at log
    apply frequent_success d hp size up small
    unfold u
    linarith only [log]

/-- Rounding the rate up gives positive sample size and makes the Jensen
bound for the missing signs at least the requested success probability. -/
theorem oneDrawRate_upper (hh : 0 < h) (hd : 0 < δ) (hu : δ < 1)
    (rate : oneDrawRate h δ ≤ k) :
    0 < k ∧ 1-δ ≤ Real.exp (-(Real.log 2) * (h:ℝ) * Real.exp (-(k:ℝ)/h)) := by
  have q := sub_pos.mpr hu
  have up := neg_pos.mpr (Real.log_neg q (by linarith only [hd]))
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have lg := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨one,high⟩ := max_le_iff.mp rate
  have hl := (le_div_iff₀ hp).mpr (show Real.log ((h:ℝ)*Real.log 2 / -Real.log (1-δ)) * h ≤ k
    by rw [mul_comm]; exact high)
  have b := (div_le_iff₀ up).mp ((Real.log_le_iff_le_exp (by positivity)).mp hl)
  have res := (mul_le_mul_of_nonneg_left b (Real.exp_pos (-(k:ℝ)/h)).le)
  rw [← mul_assoc _ (Real.exp _) _,← Real.exp_add,show -(k:ℝ)/h + k/h = 0 by ring,
    Real.exp_zero,one_mul] at res
  refine ⟨by exact_mod_cast (zero_lt_one.trans_le one), (Real.log_le_iff_le_exp q).mp ?_⟩
  linarith only [res]

end
end MatrixCompletion.Nonadaptive
