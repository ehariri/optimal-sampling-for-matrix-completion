import Fast.RectEstimate

/-!
# Physical work at the rectangular sampling threshold

For the two observation laws the same deterministic charge is used.
An upper count is needed only for the version that eliminates the
realized observation count in favor of the sampling threshold.
-/
noncomputable section
namespace Fast.RectRuntime

variable {a b m r : ℕ} {D μ ε p : ℝ}

theorem count_product (a b : ℕ) :
    ((a*b:ℕ):ℝ) = ((min a b:ℕ):ℝ) * (max a b:ℕ) := by
  rcases le_total a b with h | h
  · simp only [min_eq_left h,max_eq_right h,Nat.cast_mul]
  · simp only [min_eq_right h,max_eq_left h,Nat.cast_mul,mul_comm]

theorem bernoulli_count (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p ≤ min 1 (D*μ*r*Real.log (2*(max a b:ℕ))/(min a b:ℕ)))
    (hm : (m:ℝ) ≤ 2*p*(a*b:ℕ)) :
    (m:ℝ) ≤ 2*D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ)) := by
  have hs : (0:ℝ) < (min a b:ℕ) :=
    Nat.cast_pos.mpr (show 0 < min a b by omega)
  rw [count_product] at hm
  have h := (le_div_iff₀ hs).mp (hp.trans (min_le_right _ _))
  linarith only [hm, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (max a b))]

theorem rate_ge (hn : 2 ≤ max a b) (hD : 2 ≤ D) (hμ : 1 ≤ μ) :
    1 ≤ D*μ*Real.log (2*(max a b:ℕ)) := by
  have h := mul_le_mul (mul_le_mul hD hμ (by norm_num) (by positivity))
    (Runtime.log_size (show 1 ≤ max a b by omega)) (by norm_num) (by positivity)
  norm_num at h ⊢
  exact h

theorem uniform_count (hn : 2 ≤ max a b) (hr : 1 ≤ r)
    (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hm : m ≤ min (a*b) ⌈D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ))⌉₊) :
    (m:ℝ) ≤ 2*D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ)) := by
  have hN : (1:ℝ) ≤ (max a b:ℕ) := by exact_mod_cast (show 1 ≤ max a b by omega)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 1 ≤ D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ)) := by
    have h' := mul_le_mul (rate_ge hn hD hμ)
      (mul_le_mul hN hr' (by norm_num) (by positivity)) (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1).trans (rate_ge hn hD hμ))
    linarith only [h']
  have ht := Nat.ceil_lt_add_one ((by norm_num : (0:ℝ) ≤ 1).trans h)
  apply (Nat.cast_le.mpr (hm.trans (min_le_right _ _))).trans
  linarith only [ht,h]

theorem at_rate (hn : 2 ≤ max a b) (hr : 1 ≤ r)
    (hD : 2 ≤ D) (hμ : 1 ≤ μ) (hc : Rect.Costs a b m r p)
    (hm : (m:ℝ) ≤ 2*D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ))) :
    (Rect.storage a b m r p : ℝ) ≤
      1536 * D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (Rect.charge a b m r p ε : ℝ) ≤
        72007200 * D * μ * (max a b:ℕ) * (r:ℝ)^2 * Real.log (2*(max a b:ℕ))^2 *
          Real.log (2*r/ε) := by
  refine ⟨?_,fun ε he he' => Runtime.at_budget hn hr he he' hD hμ hm (hc.2 ε he he')⟩
  have hs := Nat.cast_le (α := ℝ) |>.mpr hc.1
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hs
  linarith only [hs,hm,mul_le_mul_of_nonneg_right (rate_ge hn hD hμ)
    (show (0:ℝ) ≤ (max a b:ℕ) * (r:ℝ) by positivity)]

theorem bernoulli_work (hn : 2 ≤ max a b) (hr : 1 ≤ r) (ha : r ≤ a) (hb : r ≤ b)
    (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hp : p ≤ min 1 (D*μ*r*Real.log (2*(max a b:ℕ))/(min a b:ℕ)))
    (hm : (m:ℝ) ≤ 2*p*(a*b:ℕ)) (he : 0 < ε) (he' : ε < 1) :
    (Rect.charge a b m r p ε : ℝ) ≤
      72007200 * D * μ * (max a b:ℕ) * (r:ℝ)^2 * Real.log (2*(max a b:ℕ))^2 *
        Real.log (2*r/ε) :=
  (at_rate hn hr hD hμ (Rect.costs hn hr ha hb)
    (bernoulli_count (hr.trans ha) (hr.trans hb) hp hm)).2 ε he he'

theorem uniform_work (hn : 2 ≤ max a b) (hr : 1 ≤ r) (ha : r ≤ a) (hb : r ≤ b)
    (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hm : m ≤ min (a*b) ⌈D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ))⌉₊)
    (he : 0 < ε) (he' : ε < 1) :
    (Rect.charge a b m r p ε : ℝ) ≤
      72007200 * D * μ * (max a b:ℕ) * (r:ℝ)^2 * Real.log (2*(max a b:ℕ))^2 *
        Real.log (2*r/ε) :=
  (at_rate hn hr hD hμ (Rect.costs hn hr ha hb) (uniform_count hn hr hD hμ hm)).2 ε he he'

end Fast.RectRuntime
