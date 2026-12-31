import MatrixCompletion.FrFixedUp
import MatrixCompletion.FrBlock
import MatrixCompletion.FrDrawLow
import MatrixCompletion.FrCoverEndpoint

/-! # Minimax fixed-size rates with imperfect leverage information -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real
variable {n m r : ℕ} {α δ b : ℝ}

private theorem fr_small_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 ≤ δ) (hu : δ < 1)
    (ok : BlindFeasible .fixed n m r α δ b) :
    frSmall n m r α δ ≤ 256*b := by
  have rb : (r:ℝ)*n ≤ b := by
    obtain ⟨k,w,hw,f,c,g⟩ := ok
    change Fixed w k at f
    rw [fixed_cost hw f] at c
    rw [mul_comm]
    exact le_trans (by exact_mod_cast fr_cover_fixed hr hrm hmn ha hu g f) c
  have r0 := (show (0:ℝ) ≤ (r:ℝ)*n by positivity).trans rb
  refine max_le (by linarith only [rb,r0]) ?_
  by_cases h : 2*((r:ℝ)*n) < (n:ℝ)*min (α*r) (m:ℝ)
  · exact max_le_iff.mpr (fr_block_lower hr hrm hmn ha hd hu h ok)
  have ap := zero_lt_one.trans ha
  have qp := sub_pos.mpr hu
  let B := (n:ℝ)*min (α*r) (m:ℝ)
  have bp : 0 ≤ B := by unfold B; positivity
  have ub : (1-δ)^((1:ℝ)/r) ≤ 1 :=
    Real.rpow_le_one qp.le (sub_le_self _ hd) (by positivity)
  refine le_trans (b:=B) (max_le (mul_le_of_le_one_left bp ub) ?_)
    (by unfold B; linarith only [h,rb,r0])
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  refine ⟨bp, mul_le_mul_of_nonneg_right ?_ bp⟩
  exact (mul_le_of_le_one_left (by positivity) ub).trans (fr_order hmn ap.le)

private theorem fr_log_arith {B k l : ℝ}
    (hr : 0 < r) (hp : 0 < B) (hl : 0 < l)
    (loghit : (r:ℝ)/8*exp (-(8*k/B)) ≤ l) :
    B*(1+log ((r:ℝ)/l)) ≤ 8*B+8*k := by
  have rp : 0 < (r:ℝ) := by positivity
  have h := log_le_log (by positivity) loghit
  rw [log_mul (by positivity) (by positivity),log_div rp.ne' (by norm_num),log_exp] at h
  rw [log_div rp.ne' hl.ne']
  have j := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add,mul_neg,mul_div_cancel₀ _ hp.ne'] at j
  linarith only [j,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<8)) hp.le]

theorem fr_fixed_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1)
    (ok : BlindFeasible .fixed n m r α δ b) :
    frFixed n m r α δ / 8192 ≤ b := by
  have rp : 0 < r := by omega
  have hn := rp.trans_le (hrm.trans hmn)
  have ap := zero_lt_one.trans ha
  have qp := sub_pos.mpr hu
  have small := fr_small_lower hr hrm hmn ha hd.le hu ok
  obtain ⟨k,w,hw,f,c,g⟩ := ok
  change Fixed w k at f
  rw [fixed_cost hw f] at c
  have bp := (Nat.cast_nonneg k).trans c
  unfold frFixed
  rw [div_le_iff₀ (by norm_num)]
  split
  · next h =>
    by_cases cheap : 4*(k:ℝ) ≤ (n:ℝ)*m
    · have ll := fr_fixed_log hr hrm hmn ha hu hw f g cheap
      have la := neg_pos.mpr (log_neg qp (sub_lt_self 1 hd))
      have hm := rp.trans_le hrm
      have lf := fr_log_arith rp (by positivity) la ll
      have hq : 1/3 ≤ (1-δ)^((1:ℝ)/r) := by
        rw [rpow_def_of_pos qp,← mul_div_assoc,mul_one]
        have rp' : (0:ℝ) < r := by positivity
        refine le_trans (b:=exp (-1)) ?_ (exp_le_exp.mpr ((le_div_iff₀ rp').mpr
          (by linarith only [h])))
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_d9])
      have hB := mul_le_mul_of_nonneg_right hq
        (show 0 ≤ (n:ℝ)*min (α*r) (m:ℝ) by positivity)
      have u := hB.trans ((le_max_left _ _).trans ((le_max_right _ _).trans small))
      exact (min_le_right _ _).trans (by linarith only [lf,u,c,bp])
    exact (min_le_left _ _).trans (by linarith only [cheap,c,bp])
  · linarith only [small,bp]

/-- Two-sided minimax estimates, and Borel achievability at the same cost. -/
theorem fr_fixed_all (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) :
    frFixed n m r α δ / 8192 ≤ blindBudget .fixed n m r α δ ∧
    blindBudget .fixed n m r α δ ≤ envelopeBudget .fixed n m r α δ ∧
    envelopeBudget .fixed n m r α δ ≤ 20 * frFixed n m r α δ ∧
    FrBor .fixed n m r α (1-δ) (20 * frFixed n m r α δ) := by
  have rp : 0 < r := by omega
  have plan := fr_fixed_upper rp hrm hmn ha.le hd hu
  have env := plan.feasible
  rw [sub_sub_cancel] at env
  have map (b) (ok : EnvelopeFeasible .fixed n m r α δ b) :
      BlindFeasible .fixed n m r α δ b := ok.hidden rp hrm hmn ha.le
  have low := @fr_fixed_lower n m r α δ
  have hb : BddBelow {b | BlindFeasible .fixed n m r α δ b} :=
    ⟨_,fun b h => low hr hrm hmn ha hd hu h⟩
  refine ⟨le_csInf ⟨_,map _ env⟩ (fun b h => low hr hrm hmn ha hd hu h),
    le_csInf ⟨_,env⟩ (fun b h => csInf_le hb (map b h)),
    csInf_le ⟨_,fun b h => low hr hrm hmn ha hd hu (map b h)⟩ env,plan⟩

end
end MatrixCompletion.Nonadaptive
