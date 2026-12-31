import Mathlib

/-!
# Sampling without replacement and disjoint omissions

The ratio counts masks of a given size that avoid a prescribed set.
The proof of negative correlation uses monotonicity in the population
size, including the case where the first avoidance event has zero mass.
-/

noncomputable section
namespace Fast.LowerBound

def ratio (N m d : ℕ) : ℝ := ((N-d).choose m : ℝ) / (N.choose m : ℝ)

variable {N L m d : ℕ}

theorem ratio_nonneg (N m d : ℕ) : 0 ≤ ratio N m d := by
  unfold ratio
  positivity

@[simp] theorem ratio_zero (N d : ℕ) : ratio N 0 d = 1 := by simp [ratio]

/-- One more entry is drawn from the positions that remain. -/
theorem ratio_succ (N m d : ℕ) :
    ratio N (m+1) d = ratio N m d * (((N-m-d:ℕ):ℝ) / ((N-m:ℕ):ℝ)) := by
  have hc : (0:ℝ) < m+1 := by positivity
  have he (n : ℕ) :
      (n.choose (m+1):ℝ) * (m+1) = (n.choose m:ℝ) * ((n-m:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n m
  rw [ratio,ratio,← mul_div_mul_right _ _ hc.ne',he,he,div_mul_div_comm,
    show N-d-m = N-m-d by omega]

theorem ratio_product (hm : m ≤ N) (d : ℕ) :
    ratio N m d = ∏ i ∈ Finset.range m, (((N-i-d:ℕ):ℝ) / ((N-i:ℕ):ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ratio_succ,ih (by omega),Finset.prod_range_succ]

private theorem fraction_mono (hl : 0 < L) (hle : L ≤ N) (d : ℕ) :
    ((L-d:ℕ):ℝ) / (L:ℝ) ≤ ((N-d:ℕ):ℝ) / (N:ℝ) := by
  have hn := hl.trans_le hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  by_cases hd : d ≤ L
  · rw [Nat.cast_sub hd,Nat.cast_sub (hd.trans hle)]
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    linarith only [h]
  · rw [Nat.sub_eq_zero_of_le (by omega : L ≤ d), Nat.cast_zero, zero_mul]
    positivity

theorem ratio_mono (hm : m ≤ L) (hle : L ≤ N) (d : ℕ) :
    ratio L m d ≤ ratio N m d := by
  rw [ratio_product hm,ratio_product (hm.trans hle)]
  refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
  intro i hi
  have := Finset.mem_range.mp hi
  exact fraction_mono (by omega) (by omega) d

theorem ratio_pair (N m a b : ℕ) :
    ratio N m (a+b) ≤ ratio N m a * ratio N m b := by
  by_cases h : m ≤ N-a
  · have hn : ((N-a).choose m:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    calc
      _ = ratio N m a * ratio (N-a) m b := by
        rw [ratio,ratio,ratio,Nat.sub_add_eq]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio_mono h (Nat.sub_le _ _) b) (ratio_nonneg ..)
  · refine le_trans ?_ (mul_nonneg (ratio_nonneg ..) (ratio_nonneg ..))
    simp [ratio,Nat.choose_eq_zero_of_lt (by omega : N-(a+b) < m)]

theorem exp_floor {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h : 1 + 2*x ≤ Real.exp (2*x) := by linarith only [Real.add_one_le_exp (2*x)]
  have h' := mul_le_mul_of_nonneg_left h (by linarith only [hx'] : 0 ≤ 1-x)
  nlinarith only [h',mul_nonneg hx (by linarith only [hx'] : 0 ≤ 1-2*x)]

/-- A lower bound uniform in the number of entries already exposed. -/
theorem ratio_lower (hn : 0 < N) (hm : 2*m ≤ N) (hd : 4*d ≤ N) :
    Real.exp (-(4*m*d/N : ℝ)) ≤ ratio N m d := by
  have hm' : m ≤ N := by omega
  have hd' : 4 * (d:ℝ) ≤ N := by exact_mod_cast hd
  have hx : 2*(d:ℝ)/N ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hd'])
  rw [show -(4*m*d/N : ℝ) = (m:ℝ)*(-(2*(2*(d:ℝ)/N))) by ring,
    Real.exp_nat_mul,ratio_product hm']
  calc
    _ = ∏ _ ∈ Finset.range m, Real.exp (-(2*(2*(d:ℝ)/N))) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      intro i hi
      have := Finset.mem_range.mp hi
      have hi' : 0 < N-i := by omega
      apply (exp_floor (by positivity) hx).trans
      rw [Nat.cast_sub (by omega : d ≤ N-i),sub_div,div_self (by positivity)]
      apply sub_le_sub_left
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have he : (N:ℝ) ≤ 2 * ((N-i:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 2*(N-i))
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

end Fast.LowerBound
