import MatrixCompletion.ImpHyper
import MatrixCompletion.FixPairs

/-! # Averaging pairs of observations over fixed-size active supports -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical
variable {n m a b : ℕ}

private def both (x y : Fin n) (S : Finset (Fin n)) : ℝ :=
  if x ≠ y ∧ x ∈ S ∧ y ∈ S then 1 else 0

private theorem both_nonneg (x y : Fin n) (S : Finset (Fin n)) : 0 ≤ both x y S := by
  unfold both
  split <;> norm_num

private theorem avoid_one (hn : 0 < n) (a : ℕ) :
    ((n-1).choose a : ℝ) = (n.choose a : ℝ) * (1 - (a:ℝ)/n) := by
  by_cases ha : a ≤ n
  · have eq := Nat.choose_mul_succ_eq (n-1) a
    rw [Nat.sub_add_cancel hn] at eq
    have h := congrArg (Nat.cast : ℕ → ℝ) eq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at h
    apply mul_right_cancel₀ (by positivity : (n:ℝ) ≠ 0)
    rw [h, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  rw [Nat.choose_eq_zero_of_lt (show n-1 < a by omega),
    Nat.choose_eq_zero_of_lt (show n < a by omega), Nat.cast_zero, zero_mul]

private def ratio (n a : ℕ) : ℝ := ((a:ℝ)*(a-1))/(n*(n-1:ℝ))

private theorem ratio_nonneg (hn : 0 < n) (a : ℕ) : 0 ≤ ratio n a := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases ha : a = 0
  · simp [ha,ratio]
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha'))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))

private theorem distinct_both (ha : a ≤ n) (x y : Fin n) (ne : x ≠ y) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard a, both x y S) =
      (n.choose a:ℝ) * ratio n a := by
  have hn : 2 ≤ n := by omega
  have eq (S : Finset (Fin n)) :
      both x y S = (1:ℝ) - (if Disjoint {x} S then 1 else 0) -
        (if Disjoint {y} S then 1 else 0) + (if Disjoint {x,y} S then 1 else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [both, ne, disjoint_insert_left, disjoint_singleton_left, hx, hy]
  have size : ({x,y} : Finset _).card = 2 := by simp [ne]
  calc
    _ = (n.choose a:ℝ) - ((n-1).choose a : ℝ) - ((n-1).choose a : ℝ) +
        ((n-2).choose a : ℝ) := by
      simp_rw [eq, sum_add_distrib, sum_sub_distrib]
      rw [imp_hyper _ ha, imp_hyper _ ha, imp_hyper _ ha, size, card_singleton, card_singleton]
      simp [card_powersetCard]
    _ = _ := by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hp : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
      rw [show n-2 = n-1-1 by omega, avoid_one (by omega : 0 < n-1),
        avoid_one (by omega : 0 < n), Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,ratio]
      field_simp
      ring

private theorem both_sum_le (hn : 0 < n) (ha : a ≤ n) (x y : Fin n) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard a, both x y S) ≤
      (n.choose a:ℝ) * ratio n a := by
  by_cases ne : x = y
  · simp only [both, ne, ne_eq, not_true_eq_false, false_and, if_false, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (ratio_nonneg hn a)
  exact (distinct_both ha x y ne).le

private theorem pairs_eq (S : Finset (Fin n)) (T : Finset (Fin m)) (Ω : Sample n m) :
    ((activePairs S T Ω).card : ℝ) =
      ∑ p ∈ Ω ×ˢ Ω, both p.1.1 p.2.1 S * both p.1.2 p.2.2 T := by
  rw [activePairs, ← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  unfold both
  split_ifs <;> grind

private theorem pair_total (hn : 0 < n) (hm : 0 < m) (ha : a ≤ n) (hb : b ≤ m)
    (Ω : Sample n m) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard a,
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard b, ((activePairs S T Ω).card : ℝ)) ≤
    (n.choose a : ℝ) * (m.choose b : ℝ) * (Ω.card : ℝ)^2 * ratio n a * ratio m b := by
  simp_rw [pairs_eq, sum_comm (s := (univ : Finset (Fin m)).powersetCard b) (t := Ω ×ˢ Ω)]
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ Ω ×ˢ Ω, ((n.choose a:ℝ) * ratio n a) * ((m.choose b:ℝ) * ratio m b) := by
      refine sum_le_sum fun p _ => ?_
      rw [← sum_mul_sum]
      exact mul_le_mul (both_sum_le hn ha _ _) (both_sum_le hm hb _ _)
        (sum_nonneg fun _ _ => both_nonneg _ _ _)
        (mul_nonneg (Nat.cast_nonneg _) (ratio_nonneg hn a))
    _ = _ := by rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]; ring

/-- The exact two-label inclusion probabilities account for sampling without
replacement on each side. The number of ordered pairs is at most `Ω.card^2`. -/
theorem activePairs_sum_exact_le (hn : 2 ≤ n) (hm : 2 ≤ m) (ha : a ≤ n) (hb : b ≤ m)
    (Ω : Sample n m) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard a,
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard b, ((activePairs S T Ω).card : ℝ)) ≤
    (n.choose a : ℝ) * (m.choose b : ℝ) * (Ω.card : ℝ)^2 *
      (((a:ℝ)*(a-1))/(n*(n-1:ℝ))) * (((b:ℝ)*(b-1))/(m*(m-1:ℝ))) :=
  pair_total (by omega) (by omega) ha hb Ω

private theorem ratio_le_sq (hn : 0 < n) (ha : a ≤ n) : ratio n a ≤ ((a:ℝ)/n)^2 := by
  by_cases one : n = 1
  · rw [ratio, one]
    simp
  have hn' : (0:ℝ) < n-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [ratio, ← div_mul_div_comm, pow_two]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hn' (by positivity)).mpr ?_) (by positivity)
  linarith only [show (a:ℝ) ≤ n by exact_mod_cast ha]

/-- Simpler bound using squares of the one-label inclusion probabilities. -/
theorem activePairs_sum_le (hn : 0 < n) (hm : 0 < m) (ha : a ≤ n) (hb : b ≤ m)
    (Ω : Sample n m) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard a,
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard b, ((activePairs S T Ω).card : ℝ)) ≤
    (n.choose a : ℝ) * (m.choose b : ℝ) * (Ω.card : ℝ)^2 *
      ((a:ℝ)/n)^2 * ((b:ℝ)/m)^2 := by
  refine (pair_total hn hm ha hb Ω).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ratio_le_sq hn ha) (by positivity))
    (ratio_le_sq hm hb) (ratio_nonneg hm b) (by positivity)

end
end MatrixCompletion.Nonadaptive
