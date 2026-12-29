import MatrixCompletion.ImpNoError
import MatrixCompletion.ImpHigh
import MatrixCompletion.ImpEndpoint
import MatrixCompletion.ImpSaturated

/-! # Rank-one nonadaptive sampling with imperfect leverage information

Both experiments charge the expected number of distinct observations
separately for every permitted profile. The lower bounds allow arbitrary
finite record refinements and randomized decisions.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m : ℕ} {α δ : ℝ}

private theorem imp_interval (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    {L U : ℝ}
    (low : ∀ {b}, BlindFeasible .joint n m 1 α δ b → L ≤ b)
    (high : ∃ b, EnvelopeFeasible .joint n m 1 α δ b ∧ b ≤ U) :
    L ≤ blindBudget .joint n m 1 α δ ∧
    blindBudget .joint n m 1 α δ ≤ envelopeBudget .joint n m 1 α δ ∧
    envelopeBudget .joint n m 1 α δ ≤ U := by
  have link {b : ℝ} (h : EnvelopeFeasible .joint n m 1 α δ b) :
      BlindFeasible .joint n m 1 α δ b := h.hidden one_pos hm hmn ha
  obtain ⟨b,hb,upper⟩ := high
  have lb : BddBelow {x | BlindFeasible .joint n m 1 α δ x} :=
    ⟨L,fun _ h => low h⟩
  have lb' : BddBelow {x | EnvelopeFeasible .joint n m 1 α δ x} :=
    ⟨L,fun _ h => low (link h)⟩
  exact ⟨le_csInf ⟨b,link hb⟩ (fun _ h => low h),
    le_csInf ⟨b,hb⟩ (fun _ h => csInf_le lb (link h)),
    (csInf_le lb' hb).trans upper⟩

/-- Required success at most 9/10, including zero. -/
theorem imp_low (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 1/10 ≤ δ) (hu : δ ≤ 1) :
    ((1-δ)*n*min α (m:ℝ))/2 ≤ blindBudget .joint n m 1 α δ ∧
    blindBudget .joint n m 1 α δ ≤ envelopeBudget .joint n m 1 α δ ∧
    envelopeBudget .joint n m 1 α δ ≤ 256*((1-δ)*n*min α (m:ℝ)) :=
  imp_interval hm hmn ha (imp_low_lower hm hmn ha hu)
    ⟨_,imp_low_upper hm hmn ha hd hu,le_rfl⟩

/-- High confidence, uniform even when the incoherence level approaches one. -/
theorem imp_high (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    n * impWidth m α δ / 18 ≤ blindBudget .joint n m 1 α δ ∧
    blindBudget .joint n m 1 α δ ≤ envelopeBudget .joint n m 1 α δ ∧
    envelopeBudget .joint n m 1 α δ ≤ 4*n*impWidth m α δ :=
  imp_interval hm hmn ha (imp_high_lower hm hmn ha hd hu)
    (imp_high_upper hm hmn ha hd hu)

/-- At zero error even randomized masks must hit every possible support. -/
theorem imp_zero (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    let cap := (m:ℝ) - (⌈(m:ℝ)/α⌉₊:ℝ) + 1
    n * cap ≤ blindBudget .joint n m 1 α 0 ∧
    blindBudget .joint n m 1 α 0 ≤ envelopeBudget .joint n m 1 α 0 ∧
    envelopeBudget .joint n m 1 α 0 ≤ 8*n*cap := by
  intro cap
  refine imp_interval hm hmn ha (imp_zero_lower hm hmn ha)
    ⟨_,imp_det hm hmn ha le_rfl,?_⟩
  have ap : 0 < α := zero_lt_one.trans_le ha
  have hl : ⌈(m:ℝ)/α⌉₊ ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  have one : 1 ≤ cap := by
    unfold cap
    linarith only [show (⌈(m:ℝ)/α⌉₊:ℝ) ≤ m by exact_mod_cast hl]
  have slack : m*(1-1/α) ≤ cap := by
    unfold cap
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ m/α)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add one slack) (Nat.cast_nonneg (α:=ℝ) n)]

end
end MatrixCompletion.Nonadaptive
