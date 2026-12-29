import MatrixCompletion.DeltaBase
import MatrixCompletion.LevIID

/-! # Simultaneous hidden-sign weights under independent draws

For disjoint boxes, one draw can raise at most one factor. This gives a
product bound for the expected weight, even though the box hits depend
on each other. The proof works for every number of draws, including zero.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m K : ℕ}

/-- A draw sets the factor for the box it hits to one. The resulting product
has expectation at most the product of the updated individual means. -/
private theorem one_draw (p : Law n m) (B : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (b : Fin K → ℝ)
    (lo : ∀ i, 0 ≤ b i) (hi : ∀ i, b i ≤ 1) (J : Finset (Fin K)) :
    (∑ e, p.prob e * ∏ i ∈ J, (if e ∉ B i then b i else 1)) ≤
      ∏ i ∈ J, (b i + (1 - b i) * ∑ e ∈ B i, p.prob e) := by
  let c (e : Entry n m) (i : Fin K) := if e ∉ B i then b i else 1
  let q (i : Fin K) := ∑ e ∈ B i, p.prob e
  let u (i : Fin K) := b i + (1-b i) * q i
  have nn (i) : 0 ≤ (1-b i)*q i :=
    mul_nonneg (sub_nonneg.mpr (hi i)) (sum_nonneg fun e _ => p.nonneg e)
  change (∑ e, p.prob e * ∏ i ∈ J, c e i) ≤ ∏ i ∈ J, u i
  induction J using Finset.induction_on with
  | empty => simp [p.mass]
  | @insert i J fresh ih =>
    have low : ∏ j ∈ J, b j ≤ ∏ j ∈ J, u j :=
      prod_le_prod (fun j _ => lo j) (fun j _ => le_add_of_nonneg_right (nn j))
    have expand : (∑ e, p.prob e * ∏ j ∈ insert i J, c e j) =
        b i * (∑ e, p.prob e * ∏ j ∈ J, c e j) +
        (1 - b i) * q i * ∏ j ∈ J, b j := by
      have mass : q i = ∑ e, if e ∈ B i then p.prob e else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [mass,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [prod_insert fresh]
      by_cases h : e ∈ B i
      · have other : ∏ j ∈ J, c e j = ∏ j ∈ J, b j := by
          refine prod_congr rfl fun j hj => ?_
          have ne : i ≠ j := fun eq => fresh (eq ▸ hj)
          exact if_pos (disjoint_left.mp (ds i j ne) h)
        rw [other, if_pos h, show c e i = 1 from if_neg (not_not.mpr h)]
        ring
      · rw [if_neg h, show c e i = b i from if_pos h]
        ring
    rw [expand,prod_insert fresh]
    change _ ≤ (b i + (1-b i)*q i) * _
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (lo i))
      (mul_le_mul_of_nonneg_left low (nn i))

private def weightOn (B : Fin K → Sample n m) (J : Finset (Fin K)) (Ω : Sample n m) : ℝ :=
  ∏ i ∈ J, if Disjoint Ω (B i) then (1/2 : ℝ) else 1

private def avgWeight (p : Law n m) (B : Fin K → Sample n m)
    (k : ℕ) (J : Finset (Fin K)) : ℝ :=
  ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * weightOn B J (univ.image x)

private theorem avgWeight_succ (p : Law n m) (B : Fin K → Sample n m)
    (k : ℕ) (J : Finset (Fin K)) :
    avgWeight p B (k+1) J =
      ∑ e, p.prob e * avgWeight p B k (J.filter fun i => e ∉ B i) := by
  let a := Fin.consEquiv (n := k) (fun _ => Entry n m)
  unfold avgWeight
  rw [← a.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have mask : univ.image (a (e,f)) = insert e (univ.image f) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ]
    simp [a, Fin.consEquiv, eq_comm]
  have adj : weightOn B J (insert e (univ.image f)) =
      weightOn B (J.filter fun i => e ∉ B i) (univ.image f) := by
    unfold weightOn
    rw [prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : e ∈ B i <;> simp [disjoint_insert_left,h]
  rw [mask,adj,Fin.prod_univ_succ]
  simp [a, Fin.consEquiv, mul_assoc]

/-- Condition on the first draw. This removes the box already hit, if any,
so induction applies to a possibly smaller set of designated signs. -/
private theorem avgWeight_le (p : Law n m) (B : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (k : ℕ) (J : Finset (Fin K)) :
    avgWeight p B k J ≤ ∏ i ∈ J, (1 - (1 - ∑ e ∈ B i, p.prob e)^k / 2) := by
  induction k generalizing J with
  | zero => simp [avgWeight,weightOn,show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
  | succ k ih =>
    let q (i : Fin K) := ∑ e ∈ B i, p.prob e
    let b (i : Fin K) := 1 - (1-q i)^k / 2
    have q0 (i) : 0 ≤ q i := sum_nonneg fun e _ => p.nonneg e
    have q1 (i) : q i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
    have lo (i) : 0 ≤ b i := by
      unfold b
      linarith only [pow_le_one₀ (sub_nonneg.mpr (q1 i)) (sub_le_self 1 (q0 i)) (n := k)]
    have hi (i) : b i ≤ 1 := sub_le_self _ (div_nonneg (pow_nonneg
      (sub_nonneg.mpr (q1 i)) k) (by norm_num))
    rw [avgWeight_succ]
    refine le_trans ?_ ((one_draw p B ds b lo hi J).trans_eq ?_)
    · refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg e)
      rw [← prod_filter]
      exact ih _
    · refine prod_congr rfl fun i _ => ?_
      change b i + (1 - b i) * q i = 1 - (1-q i)^(k+1) / 2
      rw [pow_succ]
      unfold b
      ring

/-- The expected conditional success weight is at most the exponential of
minus half the expected number of missed boxes. -/
theorem iid_survival (p : Law n m) (k : ℕ) (B : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * survival B (univ.image x)) ≤
      Real.exp (-(∑ i, (1 - ∑ e ∈ B i, p.prob e)^k) / 2) := by
  refine (avgWeight_le p B ds k univ).trans ?_
  rw [← sum_neg_distrib, sum_div, Real.exp_sum]
  apply prod_le_prod
  · intro i _
    have h : ∑ e ∈ B i, p.prob e ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
    have low : 0 ≤ ∑ e ∈ B i, p.prob e := sum_nonneg fun e _ => p.nonneg e
    linarith only [pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self 1 low) (n := k)]
  · intro i _
    exact le_trans (by linarith) (Real.add_one_le_exp _)

end
end MatrixCompletion.Nonadaptive
