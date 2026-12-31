import MatrixCompletion.DeltaIid
import MatrixCompletion.HigherEntrySigns

/-! # Simultaneous coverage under independent draws

Conditioning on the first position removes the disjoint box it hit, if any.
A one-step product inequality then bounds the probability of collecting
every box by the product of its individual hit probabilities.
-/
namespace MatrixCompletion.Nonadaptive.FrDraw
noncomputable section
open Finset Classical Leverage

variable {n m k K : ℕ} {q : ℝ}

private def indicator (B : Fin K → Sample n m) (J : Finset (Fin K)) (Ω : Sample n m) : ℝ :=
  ∏ i ∈ J, if Disjoint Ω (B i) then (0 : ℝ) else 1

private def allHits (p : Law n m) (B : Fin K → Sample n m)
    (k : ℕ) (J : Finset (Fin K)) : ℝ :=
  ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * indicator B J (univ.image x)

private theorem allHits_succ (p : Law n m) (B : Fin K → Sample n m)
    (k : ℕ) (J : Finset (Fin K)) :
    allHits p B (k+1) J =
      ∑ e, p.prob e * allHits p B k (J.filter fun i => e ∉ B i) := by
  let a := Fin.consEquiv (n := k) (fun _ => Entry n m)
  unfold allHits
  rw [← a.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have mask : univ.image (a (e,f)) = insert e (univ.image f) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ]
    simp [a, Fin.consEquiv, eq_comm]
  have adj : indicator B J (insert e (univ.image f)) =
      indicator B (J.filter fun i => e ∉ B i) (univ.image f) := by
    unfold indicator
    rw [prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : e ∈ B i <;> simp [disjoint_insert_left,h]
  rw [mask,adj,Fin.prod_univ_succ]
  simp [a, Fin.consEquiv, mul_assoc]

open private one_draw from MatrixCompletion.DeltaIid in
/-- Condition on the first draw. This removes the box already hit, if any,
so induction applies to a possibly smaller set of designated boxes. -/
private theorem allHits_le (p : Law n m) (B : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (k : ℕ) (J : Finset (Fin K)) :
    allHits p B k J ≤ ∏ i ∈ J, (1 - (1 - ∑ e ∈ B i, p.prob e)^k) := by
  induction k generalizing J with
  | zero => simp [allHits,indicator]
  | succ k ih =>
    let q (i : Fin K) := ∑ e ∈ B i, p.prob e
    let b (i : Fin K) := 1 - (1-q i)^k
    have q0 (i) : 0 ≤ q i := sum_nonneg fun e _ => p.nonneg e
    have q1 (i) : q i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
    have lo (i) : 0 ≤ b i := by
      unfold b
      linarith only [pow_le_one₀ (sub_nonneg.mpr (q1 i)) (sub_le_self 1 (q0 i)) (n := k)]
    have hi (i) : b i ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr (q1 i)) k)
    rw [allHits_succ]
    refine le_trans ?_ ((one_draw p B ds b lo hi J).trans_eq ?_)
    · refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg e)
      rw [← prod_filter]
      exact ih _
    · refine prod_congr rfl fun i _ => ?_
      change b i + (1 - b i) * q i = 1 - (1-q i)^(k+1)
      rw [pow_succ]
      unfold b
      ring

theorem iid_product (p : Law n m) (T : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (k : ℕ) :
    (∑ x : Fin k → Entry n m, if ∀ i, ¬ Disjoint (univ.image x) (T i) then
      ∏ t, p.prob (x t) else 0) ≤ ∏ i, (1 - (1 - ∑ e ∈ T i, p.prob e)^k) := by
  refine le_trans ?_ (allHits_le p T ds k univ)
  refine sum_le_sum fun x _ => ?_
  split
  · next h => simp [indicator,h]
  · exact mul_nonneg (prod_nonneg fun _ _ => p.nonneg _)
      (prod_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one)

open private mean_power from MatrixCompletion.LevMean in
theorem mean_hit (kp : 0 < K) (hp : 0 ≤ q) (u : Fin K → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ 1)
    (bound : q ≤ ∏ i, (1 - (1-u i)^k)) :
    q^((K:ℝ)⁻¹) ≤ 1-(1-(∑ i, u i)/K)^k := by
  have pos : (0:ℝ) < K := by positivity
  let a (i) := 1-(1-u i)^k
  have lo (i) : 0 ≤ a i :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hu i)) (sub_le_self 1 (hn i)))
  have count : ∑ _ : Fin K, (1:ℝ) = K := by simp
  have geom := Real.geom_mean_le_arith_mean univ (fun _ => 1) a
    (fun _ _ => zero_le_one) (by rw [count]; exact pos) (fun i _ => lo i)
  simp only [count,Real.rpow_one,one_mul] at geom
  refine (Real.rpow_le_rpow hp bound (by positivity)).trans (geom.trans ?_)
  unfold a
  rw [div_le_iff₀' pos,sum_sub_distrib,count,mul_sub,mul_one]
  exact sub_le_sub_left (mean_power pos u hu) _

end
end MatrixCompletion.Nonadaptive.FrDraw
