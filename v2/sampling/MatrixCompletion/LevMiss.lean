import MatrixCompletion.LevIID

/-! # A second-moment estimate for missed sets

The number of missed sets has variance bounded by its mean when the miss
indicators have pairwise nonpositive covariance. A quadratic majorant of
the all-hit indicator then bounds the probability that the count is zero.
-/

namespace MatrixCompletion.Leverage
noncomputable section
open Minimax Finset Classical

private theorem zero_bound {α : Type*} [Fintype α]
    (w Z : α → ℝ) (E : α → Prop) [DecidablePred E] (zero : ∀ x, E x → Z x = 0)
    (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (a : ℝ) (first : ∑ x, w x * Z x = a)
    (second : ∑ x, w x * Z x ^ 2 ≤ a^2 + a) (ha : 1/2 ≤ a) :
    (∑ x, if E x then w x else 0) ≤ 2/3 := by
  have pos : 0 < (a+1)^2 := by
    have : 0 < a := by linarith
    positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ((a+1)^2 * w x - 2*(a+1) * (w x * Z x) + w x * Z x ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      by_cases he : E x
      · simp [he, zero x he]
      rw [if_neg he, mul_zero]
      convert mul_nonneg (hw x) (sq_nonneg (a+1-Z x)) using 1
      ring
    _ ≤ (a+1)^2 * 1 - 2*(a+1)*a + (a^2 + a) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, total, first]
      exact add_le_add_left second _
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 2*a-1 by linarith)
                            (show 0 ≤ a+1 by linarith)]

private theorem miss_count {α : Type*} [Fintype α] {K : ℕ}
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (D : α → Fin K → Prop) [∀ x, DecidablePred (D x)] (q : Fin K → ℝ)
    (single : ∀ i, (∑ x, if D x i then w x else 0) = q i)
    (joint : ∀ i j, i ≠ j →
      (∑ x, if D x i ∧ D x j then w x else 0) ≤ q i * q j)
    (mean : (1:ℝ)/2 ≤ ∑ i, q i)
    (E : α → Prop) [DecidablePred E] (hE : ∀ x, E x → ¬ ∃ i, D x i) :
    (∑ x, if E x then w x else 0) ≤ 2/3 := by
  let I (x : α) (i : Fin K) : ℝ := if D x i then 1 else 0
  let Z (x : α) := ∑ i, I x i
  have zero (x) (hx : E x) : Z x = 0 := by
    have h := hE x hx
    push_neg at h
    simp [Z,I,h]
  have first : ∑ x, w x * Z x = ∑ i, q i := by
    simp_rw [Z, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simpa [I, mul_ite] using single i
  have pair (i j : Fin K) :
      ∑ x, w x * (I x i * I x j) ≤ q i * q j + if i = j then q i else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ = q i := by
          refine Eq.trans (sum_congr rfl fun x _ => ?_) (single i)
          by_cases hx : D x i <;> simp [I,hx]
        _ ≤ _ := le_add_of_nonneg_left (mul_self_nonneg _)
    rw [if_neg h,add_zero]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (joint i j h)
    by_cases hi : D x i <;> by_cases hj : D x j <;> simp [I,hi,hj]
  refine zero_bound w Z E zero hw total _ first ?_ mean
  calc
    _ = ∑ i, ∑ j, ∑ x, w x * (I x i * I x j) := by
      simp_rw [Z,sq,sum_mul_sum,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, ∑ j, (q i * q j + if i = j then q i else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
    _ = _ := by simp [sq, sum_mul_sum, sum_add_distrib]

/-- If the expected number of missed sets is at least one half, the probability of
hitting every designated set is at most two thirds. Draws are independent
and the designated sets of positions are disjoint. -/
theorem hit_bound {n m K k : ℕ} (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hs : ∑ e, p e = 1) (B : Fin K → Sample n m)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (mean : (1:ℝ)/2 ≤ ∑ i, (1 - ∑ e ∈ B i, p e)^k) :
    (∑ x : Fin k → Entry n m, if hitsAll B (univ.image x) then ∏ t, p (x t) else 0) ≤ 2/3 := by
  exact miss_count (fun x : Fin k → Entry n m => ∏ t, p (x t))
    (fun x => prod_nonneg (fun t _ => hp (x t))) (iid_total k p hs)
    (fun x i => Disjoint (univ.image x) (B i)) _
    (fun i => iid_miss k p hs (B i))
    (fun i j hij => iid_miss_neg_corr k p hp hs (B i) (B j) (disj i j hij))
    mean (fun x => hitsAll B (univ.image x)) (fun _ h => h)

end
end MatrixCompletion.Leverage
