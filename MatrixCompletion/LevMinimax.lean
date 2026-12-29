import MatrixCompletion.LevLower
import MatrixCompletion.LevPlan
import MatrixCompletion.LevRecovery

/-! # The minimax number of draws with a leverage-score oracle -/
namespace MatrixCompletion.Leverage
noncomputable section
open Finset Classical
variable {n m r k : ℕ} {X : Mat n m}

private theorem threshold (rate : 2^43 * scale n m r ≤ (k:ℝ)) :
    8796093022208 * (r:ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m) ≤ k := by
  simpa only [scale, mul_assoc, show (2:ℝ)^43 = 8796093022208 by norm_num] using rate

/-- The same score-only product sampling plan and unweighted decoder give
both the polynomial and the constant error guarantees on every input. -/
theorem leverage_upper (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (rate : 2^43 * scale n m r ≤ (k:ℝ)) (S : CompactSVD X r) :
    error (productPlan hn hm r) (nuclearDecoder n m k) S ≤
      min (((n:ℝ)+m)⁻¹^3) (1/10) := by
  refine (error_le _ _).trans (le_min ?_ ?_)
  · exact sub_le_comm.mp (product_recovery S hn hm hr (threshold rate))
  · rw [sub_le_comm]
    rw [show (1:ℝ) - 1/10 = 9/10 by norm_num]
    exact product_recovery_90 S hn hm hr (threshold rate)

private theorem half_scale (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) :
    1/2 ≤ scale n m r := by
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have lg : 1/2 ≤ Real.log ((n:ℝ)+m) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) two]
  have pos : (1:ℝ) ≤ (r:ℝ) * (max n m : ℕ) := by
    exact_mod_cast (show 1 ≤ r * max n m from Nat.mul_pos hr (by omega))
  exact lg.trans (le_mul_of_one_le_left (by linarith) pos)

/-- A finite two-sided inequality on the infimum over iid sampling plans
and randomized decoders, both permitted to use the leverage scores.
Integer rounding is included. -/
theorem leverage_minimax (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) :
    scale n m r / 2^10 ≤ minimax n m r ∧
    minimax n m r ≤ (2^43 + 2) * scale n m r := by
  have hn := hr.trans_le hrn
  have hm := hr.trans_le hrm
  have low : ∀ b ∈ budgets n m r, scale n m r / 2^10 ≤ b := by
    rintro _ ⟨k,rfl,P,A,h⟩
    by_contra! small
    obtain ⟨Y,S,_,_,bad⟩ := leverage_lower hr hrn hrm
      (by simpa only [show (2:ℝ)^10 = 1024 by norm_num] using small.le) P A
    linarith only [bad, h Y S]
  let k := ⌈2^43 * scale n m r⌉₊
  have good : (k:ℝ) ∈ budgets n m r := by
    refine ⟨k,rfl,productPlan hn hm r,nuclearDecoder n m k,fun Y S => ?_⟩
    exact (leverage_upper hn hm hr (Nat.le_ceil _) S).trans (min_le_right _ _)
  have half := half_scale hr hrn hrm
  have ub : (k:ℝ) ≤ (2^43 + 2) * scale n m r := by
    have h : 0 ≤ 2^43 * scale n m r := mul_nonneg (by positivity) (by linarith)
    exact (Nat.ceil_lt_add_one h).le.trans (by linarith only [half])
  exact ⟨le_csInf ⟨_,good⟩ low, (csInf_le ⟨_,fun _ hb => low _ hb⟩ good).trans ub⟩

end
end MatrixCompletion.Leverage
