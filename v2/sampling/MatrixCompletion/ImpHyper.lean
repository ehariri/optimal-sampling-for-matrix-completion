import MatrixCompletion.Foundations

/-! # Counting avoided and hit supports in uniform fixed-size samples -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

-- Keep the sampling feasibility hypothesis in the public interface even though
-- the combinatorial identity also holds when there are no samples.
set_option linter.unusedVariables false in
/-- A sample missing the specified support is a subset of its complement. -/
theorem imp_hyper {m b : ℕ} (S : Finset (Fin m)) (hb : b ≤ m) :
    (∑ T ∈ (univ : Finset (Fin m)).powersetCard b, if Disjoint S T then (1:ℝ) else 0) =
      ((m-S.card).choose b : ℝ) := by
  have sets : ((univ : Finset (Fin m)).powersetCard b).filter (Disjoint S) =
      Sᶜ.powersetCard b := by
    ext T
    simp [mem_powersetCard, subset_compl_iff_disjoint_left, and_comm]
  rw [sum_boole, sets, card_powersetCard, card_compl, Fintype.card_fin]

private theorem imp_choose_step {m b : ℕ} (hm : 0 < m) (hb : b ≤ m) :
    ((m-1).choose b : ℝ) * m = (m.choose b : ℝ) * (m-b : ℝ) := by
  have h := Nat.choose_mul_succ_eq (m-1) b
  rw [Nat.sub_add_cancel hm] at h
  have eq := congrArg (Nat.cast : ℕ → ℝ) h
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb] at eq

/-- A union bound on the probability that the sample hits a support. -/
theorem imp_hit_upper {m b : ℕ} (hm : 0 < m) (S : Finset (Fin m)) (hb : b ≤ m) :
    (∑ T ∈ (univ : Finset (Fin m)).powersetCard b, if Disjoint S T then (0:ℝ) else 1) ≤
      (m.choose b : ℝ) * (S.card * (b:ℝ) / m) := by
  let samples := (univ : Finset (Fin m)).powersetCard b
  have single (i : Fin m) :
      (∑ T ∈ samples, if i ∈ T then (1:ℝ) else 0) = (m.choose b : ℝ) * b / m := by
    have total : (∑ T ∈ samples, if i ∈ T then (1:ℝ) else 0) +
        (∑ T ∈ samples, if Disjoint {i} T then (1:ℝ) else 0) = m.choose b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _T ∈ samples, (1:ℝ) := by
          apply sum_congr rfl
          intro T _
          by_cases hi : i ∈ T <;> simp [disjoint_singleton_left, hi]
        _ = _ := by simp [samples, card_powersetCard]
    have miss := imp_hyper {i} hb
    rw [card_singleton] at miss
    rw [miss] at total
    apply (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).2
    rw [eq_sub_of_add_eq total, sub_mul, imp_choose_step hm hb]
    ring
  calc
    _ ≤ ∑ T ∈ samples, ∑ i ∈ S, if i ∈ T then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro T _
      have nonneg (j : Fin m) (_ : j ∈ S) : (0:ℝ) ≤ if j ∈ T then 1 else 0 := by
        split <;> norm_num
      by_cases h : Disjoint S T
      · rw [if_pos h]
        exact sum_nonneg nonneg
      rw [if_neg h]
      obtain ⟨i,hi,hit⟩ := not_disjoint_iff.mp h
      exact le_trans (by simp [hit] : (1:ℝ) ≤ if i ∈ T then 1 else 0)
        (single_le_sum (f := fun j => if j ∈ T then (1:ℝ) else 0) nonneg hi)
    _ = _ := by
      rw [sum_comm]
      simp_rw [single]
      rw [sum_const, nsmul_eq_mul]
      ring

/-- Multiply lower bounds for the successive conditional avoidance factors. -/
theorem imp_hyper_lower {m b k : ℕ} {x : ℝ} (hb : b ≤ m) (hk : k ≤ m-b) (hx : 0 ≤ x)
    (safe : ∀ i : ℕ, i < k → x * ((m:ℝ)-i) ≤ (m:ℝ)-i-b) :
    (m.choose b : ℝ) * x^k ≤ ((m-k).choose b : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := by omega
    have pos : (0:ℝ) < ↑(m-k) := by exact_mod_cast Nat.sub_pos_of_lt hkm
    have step : x * (↑(m-k) : ℝ) ≤ ↑(m-k) - (b:ℝ) := by
      rw [Nat.cast_sub hkm.le]
      exact safe k (Nat.lt_succ_self k)
    have prev := ih (by omega) (fun i hi => safe i (Nat.lt_succ_of_lt hi))
    apply le_of_mul_le_mul_right _ pos
    rw [pow_succ, ← Nat.sub_sub, imp_choose_step (by omega : 0 < m-k) (by omega : b ≤ m-k)]
    calc
      _ = ((m.choose b : ℝ) * x^k) * (x * ↑(m-k)) := by ring
      _ ≤ _ := mul_le_mul prev step (mul_nonneg hx pos.le) (by positivity)

end MatrixCompletion.Nonadaptive
