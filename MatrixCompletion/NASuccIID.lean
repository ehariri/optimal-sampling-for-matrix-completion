import MatrixCompletion.NASuccBase
import MatrixCompletion.NAPoint

/-! # Coupling successive weighted draws to iid draws

Complete a partial mask by successive draws until it contains k entries.
The expected payoff of the completion stays unchanged by an iid draw
before the kth distinct entry. Afterwards it increases for increasing events.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m : ℕ}

namespace SuccessiveDraw

variable (p : Law n m) (k : ℕ) (E : Sample n m → Prop)

private def payoff (S : Sample n m) : ℝ := chance (fill p (k - S.card) S) E

private theorem finished (S : Sample n m) (hs : k ≤ S.card) :
    payoff p k E S = if E S then 1 else 0 := by
  rw [payoff, Nat.sub_eq_zero_of_le hs, fill, chance_point]

private theorem harmonic (hk : k ≤ (active p).card) (S : Sample n m) (hs : S.card < k) :
    ∑ x, p.prob x * payoff p k E (insert x S) = payoff p k E S := by
  let A := active p \ S
  let q := payoff p k E
  have pos := remaining_pos p S (hs.trans_le hk)
  have eq : q S * (∑ x ∈ A, p.prob x) = ∑ x ∈ A, p.prob x * q (insert x S) := by
    apply (eq_div_iff pos.ne').mp
    change chance (fill p (k-S.card) S) E = _
    rw [show k-S.card = (k-(S.card+1))+1 by omega]
    rw [chance, ← sum_filter]
    simp only [fill, ← sum_div]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    dsimp [q, payoff, chance]
    rw [card_insert_of_notMem (mem_sdiff.mp hx).2, ← sum_filter, mul_sum]
  have diff : (∑ x, (p.prob x * q (insert x S) - p.prob x * q S)) = 0 := by
    rw [← sum_subset (subset_univ A), sum_sub_distrib, ← sum_mul, mul_comm _ (q S), eq, sub_self]
    intro x _ h
    by_cases hx : x ∈ S
    · rw [insert_eq_of_mem hx,sub_self]
    · have zero : p.prob x = 0 := le_antisymm (le_of_not_gt fun hpos =>
        h (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpos⟩, hx⟩)) (p.nonneg x)
      simp [zero]
  rw [sum_sub_distrib, ← sum_mul, p.mass, one_mul, sub_eq_zero] at diff
  exact diff

private theorem subharmonic (hk : k ≤ (active p).card) (inc : Monotone E)
    (S : Sample n m) :
    payoff p k E S ≤ ∑ x, p.prob x * payoff p k E (insert x S) := by
  by_cases hs : S.card < k
  · exact (harmonic p k E hk S hs).ge
  calc
    _ = ∑ x, p.prob x * payoff p k E S := by rw [← sum_mul, p.mass, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg x)
      have large := le_of_not_gt hs
      rw [finished p k E S large,
        finished p k E _ (large.trans (card_le_card (subset_insert x S)))]
      by_cases h : E S
      · simp [h,inc (subset_insert x S) h]
      · rw [if_neg h]; split <;> norm_num

private def avg (F : Sample n m → ℝ) (j : ℕ) (S : Sample n m) : ℝ :=
  ∑ f : Fin j → Entry n m, (∏ t, p.prob (f t)) * F (S ∪ univ.image f)

private theorem avg_zero (F : Sample n m → ℝ) (S : Sample n m) :
    avg p F 0 S = F S := by simp [avg]

private theorem avg_succ (F : Sample n m → ℝ) (j : ℕ) (S : Sample n m) :
    avg p F (j+1) S = ∑ x, p.prob x * avg p F j (insert x S) := by
  let e := Fin.consEquiv (n := j) (fun _ => Entry n m)
  unfold avg
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have mask : univ.image (e (x,f)) = insert x (univ.image f) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ]
    simp [e, Fin.consEquiv, eq_comm]
  rw [mask, union_insert, insert_union, Fin.prod_univ_succ]
  simp [e, Fin.consEquiv, mul_assoc]

private theorem avg_payoff (hk : k ≤ (active p).card) (inc : Monotone E)
    (j : ℕ) (S : Sample n m) :
    payoff p k E S ≤ avg p (payoff p k E) j S ∧
      (S.card + j ≤ k → avg p (payoff p k E) j S = payoff p k E S) := by
  induction j generalizing S with
  | zero => simp [avg_zero]
  | succ j ih =>
    rw [avg_succ]
    constructor
    · exact (subharmonic p k E hk inc S).trans
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (insert x S)).1 (p.nonneg x))
    · intro h
      refine Eq.trans ?_ (harmonic p k E hk S (by omega))
      refine sum_congr rfl fun x _ => ?_
      rw [(ih _).2 (by have := card_insert_le x S; omega)]

private theorem payoff_bounds (hk : k ≤ (active p).card) (inc : Monotone E)
    (S : Sample n m) :
    (if E S then 1 else 0) ≤ payoff p k E S ∧
      payoff p k E S ≤ (if E S then 1 else 0) + (if S.card < k then 1 else 0) := by
  by_cases hs : S.card < k
  · have law := fill_law p (k-S.card) S (by omega)
    rw [if_pos hs]
    unfold payoff chance
    constructor
    · by_cases he : E S
      · rw [if_pos he, ← law.2]
        refine sum_le_sum fun T _ => ?_
        by_cases hT : fill p (k-S.card) S T = 0
        · simp [hT]
        · rw [if_pos (inc (fill_support p _ _ _ hT).1 he)]
      · rw [if_neg he]
        exact sum_nonneg fun T _ => by split <;> first | exact law.1 T | exact le_rfl
    · refine le_trans ?_ (show (1:ℝ) ≤ _ from le_add_of_nonneg_left (by split <;> norm_num))
      rw [← law.2]
      exact sum_le_sum fun T _ => by split <;> first | exact law.1 T | exact le_rfl
  · simp [finished p k E S (le_of_not_gt hs), hs]

theorem prefix_comparison (hk : k ≤ (active p).card) (inc : Monotone E) (j : ℕ) :
    chance (successiveWeight p k) E ≤
      (∑ x : Fin j → Entry n m, if E (univ.image x) then ∏ i, p.prob (x i) else 0) +
      (∑ x : Fin j → Entry n m, if (univ.image x).card < k then ∏ i, p.prob (x i) else 0) := by
  have h := (avg_payoff p k E hk inc j ∅).1
  have init : payoff p k E ∅ = chance (successiveWeight p k) E := by
    simp [payoff,successiveWeight]
  rw [init] at h
  refine h.trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  simpa only [empty_union, mul_add, mul_ite, mul_one, mul_zero] using
    mul_le_mul_of_nonneg_left (payoff_bounds p k E hk inc (univ.image f)).2
      (prod_nonneg (s := univ) fun i _ => p.nonneg (f i))

end SuccessiveDraw
open SuccessiveDraw

/-- The first k distinct entries dominate the set of entries among the first k draws. -/
theorem iid_le_successive (p : Law n m) (k : ℕ)
    (hk : k ≤ (univ.filter fun e => 0 < p.prob e).card)
    (E : Sample n m → Prop) (inc : Monotone E) :
    (∑ x : Fin k → Entry n m, if E (univ.image x) then ∏ i, p.prob (x i) else 0) ≤
      chance (successiveWeight p k) E := by
  have h := (avg_payoff p k E hk inc k ∅).2 (by simp)
  have init : payoff p k E ∅ = chance (successiveWeight p k) E := by
    simp [payoff,successiveWeight]
  rw [← init, ← h]
  refine sum_le_sum fun f _ => ?_
  simpa only [empty_union, mul_ite, mul_one, mul_zero] using
    mul_le_mul_of_nonneg_left (payoff_bounds p k E hk inc (univ.image f)).1
      (prod_nonneg (s := univ) fun i _ => p.nonneg (f i))

end
end MatrixCompletion.Nonadaptive
