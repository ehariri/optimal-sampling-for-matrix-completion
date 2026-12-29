import MatrixCompletion.DeltaOneBern
import MatrixCompletion.DeltaOneBernPlan
import MatrixCompletion.DeltaOneClass

/-! # Rank-one independent inclusion for arbitrary success probabilities

One random pivot suffices when the desired success is very small.
Above that threshold use just enough entries of a deterministic cross
to reduce the remaining list of possible sign patterns.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section

private theorem small_cost {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 2) :
    x/2 ≤ 2 * Real.log (1+x) := by
  have hp : 0 < 1+x := by positivity
  have inv : (1+x)⁻¹ ≤ 1-x/4 := (inv_le_iff_one_le_mul₀ hp).mpr
    (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr ht),hx])
  linarith only [inv,Real.one_sub_inv_le_log_of_pos hp]

/-- The bound covers the upward rounding of a binary logarithm. -/
private theorem rounded_exp (j : ℕ) :
    Real.exp (((j:ℝ)+2)/2) ≤ 1 + 2^(j+1) := by
  induction j with
  | zero =>
    norm_num
    linarith only [Real.exp_one_lt_d9]
  | succ j ih =>
    have factor : Real.exp (1/2) ≤ 5/3 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith only [Real.exp_one_lt_d9]
    have two : (2:ℝ) ≤ 2^(j+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ j+1 by omega)
    rw [Nat.cast_succ,show ((j:ℝ)+1+2)/2 = ((j:ℝ)+2)/2+1/2 by ring,Real.exp_add,pow_succ]
    refine (mul_le_mul ih factor (Real.exp_pos _).le (by positivity)).trans ?_
    linarith only [two]

private theorem choose_count {h : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (large : 2 < (2:ℝ)^h * (1-δ)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ h ∧ 1-δ ≤ bitSuccess h k ∧
      (k:ℝ) ≤ 2 * Real.log (1 + (2:ℝ)^h * (1-δ)) := by
  classical
  let x := (2:ℝ)^h * (1-δ)
  have cap : x ≤ (2:ℝ)^h :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ hd)
  have exists_count : ∃ k : ℕ, x ≤ (2:ℝ)^k := ⟨h,cap⟩
  let k := Nat.find exists_count
  have enough : x ≤ (2:ℝ)^k := Nat.find_spec exists_count
  have two : 2 ≤ k := by
    by_contra! small
    have le : (2:ℝ)^k ≤ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show k ≤ 1 by omega)
    exact large.not_ge (enough.trans le)
  refine ⟨k,by omega,Nat.find_min' exists_count cap,?_,?_⟩
  · rw [bitSuccess,if_neg (by omega : k ≠ 0)]
    refine le_min (sub_le_self _ hd) ((le_div_iff₀ (by positivity)).mpr ?_)
    rwa [mul_comm]
  · have prev : (2:ℝ)^(k-1) < x :=
      lt_of_not_ge (Nat.find_min exists_count (show k-1 < k by omega))
    have lower : Real.exp ((k:ℝ)/2) ≤ 1 + 2^(k-1) := by
      obtain ⟨j,eq⟩ : ∃ j : ℕ, k = j+2 := ⟨k-2,by omega⟩
      rw [eq]
      simpa using rounded_exp j
    have xp : 0 < 1+x := by unfold x; linarith only [large]
    have lg := (Real.le_log_iff_exp_le xp).mpr
      (lower.trans (add_le_add_left prev.le 1))
    unfold x at lg
    linarith only [lg]

variable {n m : ℕ} {δ : ℝ}

/-- Thin the pivot when it alone can attain the desired success.
Otherwise take a fixed cross subset of the least sufficient size. -/
theorem one_bern_upper (hm : 0 < m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    ∃ b, Feasible .bernoulli n m 1 δ b ∧
      b ≤ 2 * Real.log (1 + (2:ℝ)^(n+m-1)*(1-δ)) := by
  rcases le_or_gt ((2:ℝ)^(n+m-1)*(1-δ)) 2 with small | large
  · exact ⟨_,one_bern_small hm hmn hu small,
      small_cost (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le)) small⟩
  obtain ⟨k,hk,cap,ok,cost⟩ := choose_count hd large
  exact ⟨_,one_count_plan .bernoulli hm hmn hk cap ok,cost⟩

/-- Rank-one independent inclusion has a logarithmic expected budget
in one plus the number of sign patterns times the target success. -/
theorem one_bern_all (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1) :
    Real.log (1 + (2:ℝ)^(n+m-1)*(1-δ)) / 2 ≤ budget .bernoulli n m 1 δ ∧
    budget .bernoulli n m 1 δ ≤ 2 * Real.log (1 + (2:ℝ)^(n+m-1)*(1-δ)) := by
  obtain ⟨b,ok,ub⟩ := one_bern_upper hm hmn hd.le hu
  have lb : ∀ x ∈ {x | Feasible .bernoulli n m 1 δ x},
      Real.log (1 + (2:ℝ)^(n+m-1)*(1-δ)) / 2 ≤ x :=
    fun _ hx => one_bern_lower hm hmn hu hx
  exact ⟨le_csInf ⟨b,ok⟩ lb,(csInf_le ⟨_,fun x hx => lb x hx⟩ ok).trans ub⟩

end
end MatrixCompletion.Nonadaptive
