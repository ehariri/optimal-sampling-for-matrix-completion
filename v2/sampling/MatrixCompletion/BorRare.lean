import MatrixCompletion.BorFixed
import MatrixCompletion.HigherLog

/-! # Rare independent inclusion with exact leverage scores -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

/-- Matrix completion with a Borel decoder has a dimension-uniform
multiplicative rate. The unrestricted cost is at most the Borel cost.
The lower bound also applies outside the rare-success regime. -/
theorem bor_rare_from_boundary (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -Real.log (1-δ))
    (base : BorFeasible n m r (1-Real.exp (-((r:ℝ)*n))) (4096*((r:ℝ)*n))) :
    budget .bernoulli n m r δ ≤ borBudget n m r δ ∧
    ((r:ℝ)*n / (2*Real.exp 1)) * (1-δ)^((scoreDimension n m r : ℝ)⁻¹) ≤
      borBudget n m r δ ∧
    borBudget n m r δ ≤
      4096 * Real.exp 34 * ((r:ℝ)*n) * (1-δ)^((scoreDimension n m r : ℝ)⁻¹) := by
  have rp : 0 < r := by omega
  have hn := rp.trans_le (hrm.trans hmn)
  have hR : 0 < r*(n:ℝ) := by positivity
  have q := sub_pos.mpr hu
  have half : (r:ℝ)*n/2 ≤ scoreDimension n m r := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),mul_comm (r:ℝ)]
    exact_mod_cast scoreDimension_half hr (hrm.trans hmn)
  have he : 1-δ ≤ Real.exp (-((r:ℝ)*n)) := (Real.log_le_iff_le_exp q).mp (by linarith)
  refine ⟨bern_le_bor rp hrm hmn hd hu.le,le_trans ?_ (bor_lower rp hrm hmn hd hu.le),?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (r:ℝ)*n/(2*Real.exp 1) = (r*n/2)/Real.exp 1 by ring]
    exact div_le_div_of_nonneg_right half (Real.exp_pos _).le
  · obtain ⟨G⟩ := geometry rp hrm hmn
    have hz := flat_realized hn (rp.trans_le hrm) (G.family (Equiv.refl _))
    have plan := bor_list_upper hR half (scoreDimension_room hrm hmn)
      (by norm_num : (0:ℝ) ≤ 14) (by norm_num : (1:ℝ) ≤ 4096)
      (bor_lists rp hrm hmn) base q.le he
    rw [sub_sub_cancel,one_div,show (2:ℝ)*(14+3)=34 by norm_num] at plan
    exact bor_le hz plan

end
end MatrixCompletion.Nonadaptive
