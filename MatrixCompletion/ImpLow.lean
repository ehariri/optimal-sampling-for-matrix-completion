import MatrixCompletion.ImpRows
import MatrixCompletion.ImpRisk
import MatrixCompletion.ImpHyper

/-! # Expected cost at arbitrary positive success with hidden rank-one support -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

private theorem imp_average {n m l : ℕ} {w : Weight n m} {q : ℝ}
    (hm : 0 < m) (hl : l ≤ m) (hw : IsLaw w)
    (good : ∀ T : Finset (Fin m), T.card = l → q ≤ ∑ Ω, w Ω * impHits Ω T) :
    q * (m:ℝ) ≤ cost w * l := by
  let sets := (univ : Finset (Fin m)).powersetCard l
  have cnt : sets.card = m.choose l := by simp [sets,card_powersetCard]
  have hits (Ω : Sample n m) :
      (∑ T ∈ sets, impHits Ω T) ≤ (m.choose l:ℝ) * (Ω.card * (l:ℝ) / m) := by
    unfold impHits
    rw [sum_comm, ← imp_row_sum Ω, sum_mul, sum_div, mul_sum]
    exact sum_le_sum fun i _ => imp_hit_upper hm (observed Ω {i}) hl
  apply (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m.choose l by exact_mod_cast Nat.choose_pos hl)
  calc
    _ = ∑ _ ∈ sets, q := by rw [sum_const, cnt, nsmul_eq_mul]
    _ ≤ ∑ T ∈ sets, ∑ Ω, w Ω * impHits Ω T :=
      sum_le_sum fun T hT => good T (mem_powersetCard.mp hT).2
    _ = ∑ Ω, w Ω * ∑ T ∈ sets, impHits Ω T := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ Ω, w Ω * ((m.choose l:ℝ) * (Ω.card * (l:ℝ) / m)) :=
      sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (hits Ω) (hw.1 Ω)
    _ = _ := by
      rw [cost, sum_mul, sum_div, mul_sum]
      exact sum_congr rfl fun Ω _ => by ring

private theorem imp_round {n m : ℕ} {α δ b : ℝ}
    (hm : 0 < m) (ha : 1 ≤ α) (hu : δ ≤ 1)
    (h : (1-δ) * n * m ≤ b * (⌈(m:ℝ)/α⌉₊:ℝ)) :
    ((1-δ)*(n:ℝ)*min α (m:ℝ))/2 ≤ b := by
  have hp : 0 < α := zero_lt_one.trans_le ha
  have hl : 0 < (⌈(m:ℝ)/α⌉₊:ℝ) := by positivity
  have bound : min α (m:ℝ) * (⌈(m:ℝ)/α⌉₊:ℝ) ≤ 2*m := by
    calc
      _ ≤ min α (m:ℝ) * ((m:ℝ)/α + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
      _ ≤ α * ((m:ℝ)/α) + m := by
        rw [mul_add,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
          (min_le_right _ _)
      _ = _ := by rw [mul_div_cancel₀ _ hp.ne', two_mul]
  apply le_of_mul_le_mul_right _ hl
  have nn := mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [h, mul_le_mul_of_nonneg_left bound nn]

/-- Averaging over all supports of the minimum permitted size gives
a lower bound that retains the exact support size. -/
theorem imp_low_product {n m : ℕ} {α δ b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (f : BlindFeasible .joint n m 1 α δ b) :
    (1-δ) * n * m ≤ b * (⌈(m:ℝ)/α⌉₊:ℝ) := by
  obtain ⟨_,w,hw,_,hb,ok⟩ := f
  have hl : ⌈(m:ℝ)/α⌉₊ ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  exact (imp_average hm hl hw (imp_risk (hm.trans_le hmn) hm hmn ha hw ok)).trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

/-- The expected budget grows at least linearly with the required success
probability, including when a single supporting column is possible. -/
theorem imp_low_lower {n m : ℕ} {α δ b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) (hu : δ ≤ 1)
    (f : BlindFeasible .joint n m 1 α δ b) :
    ((1-δ)*(n:ℝ)*min α (m:ℝ))/2 ≤ b :=
  imp_round hm ha hu (imp_low_product hm hmn ha f)

end MatrixCompletion.Nonadaptive
