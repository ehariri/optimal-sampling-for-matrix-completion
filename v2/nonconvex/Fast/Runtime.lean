import Fast.RuntimeSchedule

/-!
# One-mask arithmetic and peak storage

The bounds below concern the primitive schedule in RuntimeSchedule.
They apply at the positive accuracy index used in the recovery theorem.
The exact limit has no claimed finite operation count.
-/

open Fast.Recovery Filter Topology
noncomputable section
namespace Fast.Runtime

variable {n m r : ℕ} {ε μ D : ℝ}

theorem log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

theorem log_size (hn : 1 ≤ n) : 1/2 ≤ Real.log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact log_two.trans (Real.log_le_log (by norm_num) (by linarith only [hn']))

theorem log_target (hr : 1 ≤ r) (he : 0 < ε) (he' : ε < 1) :
    Real.log 2 ≤ Real.log (2*r/ε) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ he]
  linarith only [hr',he']

theorem rounds_bound (hn : 1 ≤ n) : (rounds n : ℝ) ≤ 2*Real.log (2*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg hn'
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := Nat.ceil_lt_add_one (div_nonneg hl h₂.le)
  have h : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ h₂]
    linarith only [mul_le_mul_of_nonneg_right log_two hl]
  unfold rounds
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith only [hc,h,log_two]

theorem iterations_bound (hr : 1 ≤ r) (he : 0 < ε) (he' : ε < 1) :
    (iterations r ε : ℝ) ≤ 12*Real.log (2*r/ε) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr'
  have hu : Real.sqrt r ≤ (r:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith only [hr']⟩
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 1 ≤ 24*Real.sqrt r / ε := (le_div_iff₀ he).mpr (by linarith only [hs,he'])
  have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h₁) h₂.le)
  have h : Real.log (24*Real.sqrt r / ε) ≤ Real.log ((2:ℝ)^4 * (2*r/ε)) := by
    apply Real.log_le_log (by positivity)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [hu,hr']
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have ht := log_target hr he he'
  have ht' : 0 ≤ Real.log (2*r/ε) := h₂.le.trans ht
  have hb : Real.log (24*Real.sqrt r / ε) / Real.log 2 + 1 ≤ 12*Real.log (2*r/ε) := by
    rw [← le_sub_iff_add_le, div_le_iff₀ h₂]
    linarith only [h,ht,mul_le_mul_of_nonneg_left log_two ht']
  exact hc.le.trans hb

/-- Number of operations for the specified sparse schedule. -/
def operations (n m r : ℕ) (ε : ℝ) :=
  work n m r (rounds n) (iterations r ε)

theorem operations_bound (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (he : 0 < ε) (he' : ε < 1) :
    (operations n m r ε : ℝ) ≤
      24002400 * ((m:ℝ)*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (work_bound (m := m) hr hrn (rounds_pos hn) (iterations_spec hr he he').1)
  unfold operations
  refine h.trans ?_
  push_cast
  have h₁ := rounds_bound (show 1 ≤ n by omega)
  have h₂ := iterations_bound hr he he'
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (1000100:ℝ) * (m*r+n*(r:ℝ)^2) by positivity)) h₂ (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) ((Nat.cast_nonneg _).trans h₁))).trans_eq (by ring)

/-- Returning the full observed matrix uses fewer operations and
words than the same budgets at m = n². -/
theorem copy_bound (hn : 1 ≤ n) (hr : 1 ≤ r) (he : 0 < ε) (he' : ε < 1) :
    (copyWork n : ℝ) ≤
      24002400 * ((n:ℝ)^2*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε) ∧
    copyWords n ≤ 512*(n^2+n*r) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha := log_size hn
  have hb := log_two.trans (log_target hr he he')
  constructor
  · have hs : (n:ℝ)^2 ≤ (n:ℝ)^2*r+n*(r:ℝ)^2 :=
      (le_mul_of_one_le_right (sq_nonneg _) hr').trans (le_add_of_nonneg_right (by positivity))
    have h := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 24002400))
        ha (by norm_num) (by positivity)) hb (by norm_num)
      (mul_nonneg (by positivity) (by linarith only [ha]))
    unfold copyWork
    push_cast
    exact le_trans (by linarith only [sq_nonneg (n:ℝ)]) h
  · unfold copyWords
    linarith only [Nat.zero_le (n*n),Nat.zero_le (n*r)]


/-- Substitute a realized observation-count bound. Works identically
for a rounded uniform count or on the upper-count event for Bernoulli
sampling. -/
theorem at_budget (hn : 2 ≤ n) (hr : 1 ≤ r)
    (he : 0 < ε) (he' : ε < 1) (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hm : (m:ℝ) ≤ 2 * D * μ * n * r * Real.log (2*n))
    {w : ℕ} (hw : (w:ℝ) ≤
      24002400 * ((m:ℝ)*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε)) :
    (w:ℝ) ≤ 72007200 * D * μ * n * (r:ℝ)^2 * Real.log (2*n)^2 * Real.log (2*r/ε) := by
  have ha := log_size (show 1 ≤ n by omega)
  have hb := log_two.trans (log_target hr he he')
  have hd : 1 ≤ D * μ * Real.log (2*n) := by
    have h := mul_le_mul (mul_le_mul hD hμ (by norm_num) (by positivity)) ha
      (by norm_num) (by positivity)
    norm_num at h
    exact h
  have h : (m:ℝ)*r + n*(r:ℝ)^2 ≤ 3 * D * μ * n * (r:ℝ)^2 * Real.log (2*n) := by
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_right hd (show 0 ≤ n*(r:ℝ)^2 by positivity)]
  exact hw.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 24002400))
    (show 0 ≤ Real.log (2*n) by linarith only [ha]))
    (show 0 ≤ Real.log (2*r/ε) by linarith only [hb])).trans_eq (by ring))

/-- For any recovery event, the very same accuracy index is used by
the sparse operation bound. Peak storage is independent of accuracy. -/
theorem accuracy_and_cost [NeZero n] {d : Run n} (h : d.Event)
    (hn : 2 ≤ n) (hrn : d.r ≤ n) (he : 0 < ε) (he' : ε < 1) :
    Tendsto d.X atTop (𝓝 d.M) ∧
    ‖d.X (iterations d.r ε) - d.M‖ ≤ ε * ‖d.M‖ ∧
    (operations n d.Ω.card d.r ε : ℝ) ≤
      24002400 * ((d.Ω.card:ℝ)*d.r+n*(d.r:ℝ)^2) * Real.log (2*n) * Real.log (2*d.r/ε) ∧
    words n d.Ω.card d.r ≤ 512*(d.Ω.card+n*d.r) :=
  ⟨h.exact_limit, (conditional_recovery h).2.2.2 ε he he',
    operations_bound hn h.r_pos hrn he he', words_bound h.r_pos hrn⟩

end Fast.Runtime
