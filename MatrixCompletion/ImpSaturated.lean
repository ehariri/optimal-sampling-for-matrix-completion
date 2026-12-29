import MatrixCompletion.ImpThin
import MatrixCompletion.ImpLow

/-! # Exact rank-one budgets when the support can occupy a single column -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Minimax

/-- At α ≥ m, a hidden singleton column forces the cost of observing all
entries with probability 1-δ. This experiment works for every envelope. -/
theorem imp_saturated {n m : ℕ} {α δ : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (ham : (m:ℝ) ≤ α) (hd : 0 < δ) (hu : δ < 1) :
    blindBudget .joint n m 1 α δ = (1-δ)*(n:ℝ)*m ∧
    envelopeBudget .joint n m 1 α δ = (1-δ)*(n:ℝ)*m := by
  have ha : 1 ≤ α := le_trans (by exact_mod_cast hm) ham
  have hp := zero_lt_one.trans_le ha
  have size : ⌈(m:ℝ)/α⌉₊ = 1 := by
    refine le_antisymm (Nat.ceil_le.mpr ?_) (show 0 < ⌈(m:ℝ)/α⌉₊ by positivity)
    rw [Nat.cast_one]
    exact (div_le_one hp).mpr ham
  have full : EnvelopeFeasible .joint n m 1 α 0 ((n:ℝ)*m) := by
    refine ⟨0, fun u v _ _ _ =>
      ⟨point univ,point_law _,trivial,by simp [point_cost,Entry],
        envelope_nuclear_solves (point_law _) ?_⟩⟩
    intro X _ _ _
    rw [chance_point,if_pos (uniqueRecovery_univ X),sub_zero]
  let B := (1-δ)*(n:ℝ)*m
  have feasible : EnvelopeFeasible .joint n m 1 α δ B :=
    imp_envelope_mix full (sub_nonneg.mpr hu.le) (sub_le_self _ hd.le) (by ring)
      (by unfold B; rw [mul_assoc])
  have link {b : ℝ} (h : EnvelopeFeasible .joint n m 1 α δ b) :
      BlindFeasible .joint n m 1 α δ b := h.hidden one_pos hm hmn ha
  have low : ∀ b ∈ {b | BlindFeasible .joint n m 1 α δ b}, B ≤ b := by
    intro b hb
    simpa only [size,Nat.cast_one,mul_one] using imp_low_product hm hmn ha (δ:=δ) (b:=b) hb
  have low' : ∀ b ∈ {b | EnvelopeFeasible .joint n m 1 α δ b}, B ≤ b :=
    fun b hb => low b (link hb)
  exact ⟨le_antisymm (csInf_le ⟨B,low⟩ (link feasible)) (le_csInf ⟨B,link feasible⟩ low),
    le_antisymm (csInf_le ⟨B,low'⟩ feasible) (le_csInf ⟨B,feasible⟩ low')⟩

end MatrixCompletion.Nonadaptive
