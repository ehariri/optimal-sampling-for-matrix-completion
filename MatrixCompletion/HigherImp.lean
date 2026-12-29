import MatrixCompletion.HigherImpCost
import MatrixCompletion.ImpThin

/-! # Higher-rank expected budgets with imperfect information at every confidence -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax
variable {n m r : ℕ} {μ δ b : ℝ}

/-- The short dimension caps both the effective rank and the observation cost. -/
def higherImpRate (n m r : ℕ) (μ δ : ℝ) : ℝ :=
  min ((n:ℝ)*m) (min (μ*r) (m:ℝ)*n*Real.log ((r:ℝ)/δ))

open private cap_rate from MatrixCompletion.NAIncoherentJoint in
private theorem higher_compare (hr : 2 ≤ r) (ha : 1 ≤ μ) (hd : 0 < δ) (hu : δ < 1) :
    hiddenRate n m r μ (1/10) ≤ 16 * higherImpRate n m r μ δ := by
  have two : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have up := zero_lt_one.trans_le ha
  have lg : Real.log ((r:ℝ)/(1/10)) ≤ 16 * Real.log ((r:ℝ)/δ) := by
    have le : (r:ℝ) ≤ r/δ :=
      (le_div_iff₀ hd).mpr (mul_le_of_le_one_right rp.le hu.le)
    rw [show (r:ℝ)/(1/10) = 10 * (r:ℝ) by ring, Real.log_mul (by norm_num) rp.ne']
    linarith only [Real.log_le_log rp le, Real.log_le_log (by norm_num) two,
      Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have cap := cap_rate hr (by norm_num : (0:ℝ) < 1/10) le_rfl n m μ
  refine cap.trans ?_
  rw [higherImpRate,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  refine min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
  rw [mul_left_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left lg (by positivity)

private theorem higher_le_hidden (hr : 2 ≤ r) (hd : 0 < δ) (hu : δ < 1) :
    higherImpRate n m r μ δ ≤ hiddenRate n m r μ δ := by
  have h : δ ≤ r := hu.le.trans (by exact_mod_cast (show 1 ≤ r by omega))
  have lg := Real.log_nonneg ((one_le_div hd).mpr h)
  rw [higherImpRate, hiddenRate, Nat.cast_mul, Nat.cast_mul, ← mul_assoc μ]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) lg)

theorem higher_imp_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ μ)
    (hd : 0 < δ) (hu : δ < 1) (f : BlindFeasible .joint n m r μ δ b) :
    ((1-δ)*higherImpRate n m r μ δ) / 2^54 ≤ b := by
  have rp : 0 < r := by omega
  have q := sub_nonneg.mpr hu.le
  have le : higherImpRate n m r μ δ ≤ hiddenRate n m r μ δ := higher_le_hidden hr hd hu
  by_cases small : δ ≤ 1/10
  · have bound : hiddenRate n m r μ δ / 2^20 ≤ b :=
      blind_lower .joint hr hrm hmn ha hd small f
    have pos := hiddenRate_pos rp hrm hmn ha hd small
    have h := (mul_le_mul_of_nonneg_left le q).trans
      (mul_le_of_le_one_left pos.le (sub_le_self _ hd.le))
    linarith only [bound,pos,h]
  obtain ⟨_,w,hw,_,cost,ok⟩ := f
  obtain ⟨F,good⟩ := ok.narrow_payoff rp hrm hmn ha
  have pos := hiddenRate_pos rp hrm hmn ha (by norm_num : (0:ℝ) < 1/10) le_rfl
  have low := average_payoff (fun σ => payoff (narrowRect F σ)) hw pos.le good
    (narrow_payoff_cost hr hrm hmn ha F)
  have up := zero_lt_one.trans_le ha
  have mono : hiddenRate n m r μ δ ≤ hiddenRate n m r μ (1/10) := by
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
      (by positivity))
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_not_ge small)
  linarith only [low,cost,mul_le_mul_of_nonneg_left (le.trans mono) q]

open private cap_rate from MatrixCompletion.NAIncoherentJoint in
theorem higher_imp_upper (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ μ)
    (hd : 0 < δ) (hu : δ < 1) :
    ∃ b, EnvelopeFeasible .joint n m r μ δ b ∧
      b ≤ 2^10 * ((1-δ)*higherImpRate n m r μ δ) := by
  have rp : 0 < r := by omega
  have q := sub_nonneg.mpr hu.le
  rcases le_total δ (1/10) with small | large
  · refine ⟨_,envelope_joint_upper rp hrm hmn ha hd small,?_⟩
    have cap : hiddenRate n m r μ δ ≤ higherImpRate n m r μ δ := cap_rate hr hd small n m μ
    have pos := hiddenRate_pos rp hrm hmn ha hd small
    linarith only [cap,pos,mul_le_mul_of_nonneg_right small (pos.le.trans cap)]
  · have cmp : hiddenRate n m r μ (1/10) ≤ 16 * higherImpRate n m r μ δ :=
      higher_compare hr ha hd hu
    have pos := hiddenRate_pos rp hrm hmn ha (by norm_num : (0:ℝ) < 1/10) le_rfl
    have base := envelope_joint_upper rp hrm hmn ha (by norm_num : (0:ℝ) < 1/10) le_rfl
    refine ⟨_, imp_envelope_mix (q:=(1-δ)/(9/10)) base ?_ ?_ (by ring) le_rfl, ?_⟩
    · exact div_nonneg q (by norm_num)
    · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 9/10)).mpr (by linarith)
    · linarith only [mul_le_mul_of_nonneg_left cmp q,mul_nonneg q pos.le]

/-- The minimax expected budget for arbitrary joint masks, under either an
incoherence promise or supplied score overestimates, for all 0 < δ < 1. -/
theorem higher_imp_joint (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ μ)
    (hd : 0 < δ) (hu : δ < 1) :
    ((1-δ)*higherImpRate n m r μ δ) / 2^54 ≤ blindBudget .joint n m r μ δ ∧
    blindBudget .joint n m r μ δ ≤ envelopeBudget .joint n m r μ δ ∧
    envelopeBudget .joint n m r μ δ ≤ 2^10 * ((1-δ)*higherImpRate n m r μ δ) := by
  have link {x : ℝ} (f : EnvelopeFeasible .joint n m r μ δ x) :
      BlindFeasible .joint n m r μ δ x := f.hidden (by omega) hrm hmn ha
  have lo : ∀ x ∈ {x | BlindFeasible .joint n m r μ δ x},
      ((1-δ)*higherImpRate n m r μ δ) / 2^54 ≤ x :=
    fun _ h => higher_imp_lower hr hrm hmn ha hd hu h
  have lb : BddBelow {x | BlindFeasible .joint n m r μ δ x} := ⟨_,fun x h => lo x h⟩
  have lb' : BddBelow {x | EnvelopeFeasible .joint n m r μ δ x} :=
    ⟨_,fun x h => lo x (link h)⟩
  obtain ⟨a,ok,bound⟩ := higher_imp_upper hr hrm hmn ha hd hu
  exact ⟨le_csInf ⟨_,link ok⟩ lo,
    le_csInf ⟨_,ok⟩ (fun _ h => csInf_le lb (link h)), (csInf_le lb' ok).trans bound⟩

end
end MatrixCompletion.Nonadaptive
