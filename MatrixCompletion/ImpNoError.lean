import MatrixCompletion.ImpHigh

/-! # Zero error requires every possible support to be hit in every row -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

/-- A positive-probability mask cannot omit enough columns in one row to
hide a whole support. This remains necessary for an expected budget. -/
theorem imp_zero_lower {n m : ℕ} {α b : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (f : BlindFeasible .joint n m 1 α 0 b) :
    (n:ℝ)*((m:ℝ)-(⌈(m:ℝ)/α⌉₊:ℝ)+1) ≤ b := by
  obtain ⟨_,w,hw,_,hb,ok⟩ := f
  let l := ⌈(m:ℝ)/α⌉₊
  let D (Ω : Sample n m) := ∑ i : Fin n, ((m-(observed Ω {i}).card).choose l : ℝ)
  have zero : ∑ Ω, w Ω * D Ω ≤ 0 := by
    simpa only [zero_mul,mul_zero] using imp_hyper_total hm hmn ha hw ok
  have enough (Ω : Sample n m) (hp : 0 < w Ω) (i : Fin n) :
      (m:ℝ) - l + 1 ≤ (observed Ω {i}).card := by
    have no : w Ω * D Ω ≤ 0 :=
      (single_le_sum (f := fun S => w S * D S)
        (fun S _ => mul_nonneg (hw.1 S) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
        (mem_univ Ω)).trans zero
    have lt : m - (observed Ω {i}).card < l := by
      by_contra! h
      have pos : 0 < D Ω :=
        lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.choose_pos h))
          (single_le_sum (f := fun j => ((m-(observed Ω {j}).card).choose l : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (mem_univ i))
      exact no.not_gt (mul_pos hp pos)
    have le : (m:ℝ) + 1 ≤ (observed Ω {i}).card + (l:ℝ) := by
      exact_mod_cast (show m + 1 ≤ (observed Ω {i}).card + l by omega)
    linarith only [le]
  refine le_trans ?_ hb
  calc
    _ = ∑ Ω, w Ω * ((n:ℝ)*((m:ℝ)-l+1)) := by rw [← sum_mul,hw.2,one_mul]
    _ ≤ cost w := by
      refine sum_le_sum fun Ω _ => ?_
      rcases (hw.1 Ω).eq_or_lt with h | h
      · simp [← h]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      rw [← imp_row_sum Ω]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => enough Ω h i)

end MatrixCompletion.Nonadaptive
