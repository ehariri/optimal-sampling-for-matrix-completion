import MatrixCompletion.FixLower
import MatrixCompletion.FixHigh
import MatrixCompletion.FixEndpoint
import MatrixCompletion.ImpClassification

/-! # Rank-one minimax budgets for fixed-size nonadaptive masks

The count is common to all admissible profiles. The lower bounds permit
refined records, arbitrary dependence and randomized decisions. For
the remaining endpoints see `fix_endpoint` and `fix_error_one`.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m : ℕ} {α δ : ℝ}

private theorem fix_interval (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    {L U : ℝ}
    (low : ∀ {b}, BlindFeasible .fixed n m 1 α δ b → L ≤ b)
    (high : ∃ b, EnvelopeFeasible .fixed n m 1 α δ b ∧ b ≤ U) :
    L ≤ blindBudget .fixed n m 1 α δ ∧
    blindBudget .fixed n m 1 α δ ≤ envelopeBudget .fixed n m 1 α δ ∧
    envelopeBudget .fixed n m 1 α δ ≤ U := by
  have link {b : ℝ} (h : EnvelopeFeasible .fixed n m 1 α δ b) :
      BlindFeasible .fixed n m 1 α δ b := h.hidden one_pos hm hmn ha
  obtain ⟨b,hb,upper⟩ := high
  have lb : BddBelow {x | BlindFeasible .fixed n m 1 α δ x} :=
    ⟨L,fun _ h => low h⟩
  have lb' : BddBelow {x | EnvelopeFeasible .fixed n m 1 α δ x} :=
    ⟨L,fun _ h => low (link h)⟩
  exact ⟨le_csInf ⟨b,link hb⟩ (fun _ h => low h),
    le_csInf ⟨b,hb⟩ (fun _ h => csInf_le lb (link h)),
    (csInf_le lb' hb).trans upper⟩

/-- Strict slack and small to moderate required success. -/
theorem fix_low (hm : 0 < m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 1/10 ≤ δ) (hu : δ < 1) :
    fixRate n m α δ / 4 ≤ blindBudget .fixed n m 1 α δ ∧
    blindBudget .fixed n m 1 α δ ≤ envelopeBudget .fixed n m 1 α δ ∧
    envelopeBudget .fixed n m 1 α δ ≤ 18 * fixRate n m α δ :=
  fix_interval hm hmn ha.le (fix_low_lower hm hmn ha (by linarith) hu)
    (fix_low_upper hm hmn ha.le hd)

/-- One random cross is exactly optimal throughout this interval. -/
theorem fix_small (hm : 0 < m) (hmn : m ≤ n) (ha : 1 < α)
    (hu : δ < 1) (hq : 1-δ ≤ 1 / (min α (n:ℝ)*min α (m:ℝ))) :
    blindBudget .fixed n m 1 α δ = (↑(n+m-1:ℕ) : ℝ) ∧
    envelopeBudget .fixed n m 1 α δ = (↑(n+m-1:ℕ) : ℝ) := by
  obtain ⟨lo,link,hi⟩ := fix_interval hm hmn ha.le (fix_floor hm hmn ha hu)
    ⟨_,fix_one_cross hm hmn ha.le hq,le_rfl⟩
  exact ⟨le_antisymm (link.trans hi) lo, le_antisymm hi (lo.trans link)⟩

/-- Fixed and expected budgets have the same order at high confidence. -/
theorem fix_high (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    n * impWidth m α δ / 18 ≤ blindBudget .fixed n m 1 α δ ∧
    blindBudget .fixed n m 1 α δ ≤ envelopeBudget .fixed n m 1 α δ ∧
    envelopeBudget .fixed n m 1 α δ ≤ 4*n*impWidth m α δ :=
  fix_interval hm hmn ha (fun f => imp_high_lower hm hmn ha hd hu f.to_joint)
    (fix_high_upper hm hmn ha hd hu)

/-- The deterministic cap is optimal up to an absolute constant at zero error. -/
theorem fix_zero (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    let cap := (m:ℝ) - (⌈(m:ℝ)/α⌉₊:ℝ) + 1
    n * cap ≤ blindBudget .fixed n m 1 α 0 ∧
    blindBudget .fixed n m 1 α 0 ≤ envelopeBudget .fixed n m 1 α 0 ∧
    envelopeBudget .fixed n m 1 α 0 ≤ 8*n*cap :=
  fix_interval hm hmn ha (fun f => imp_zero_lower hm hmn ha f.to_joint)
    (fix_zero_upper hm hmn ha)

end
end MatrixCompletion.Nonadaptive
