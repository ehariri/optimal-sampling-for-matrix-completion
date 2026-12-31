import MatrixCompletion.DeltaBase
import MatrixCompletion.NASelection
import MatrixCompletion.NAPermutation

/-! # Success weights under a random permutation of the short coordinates

The hit events need not be independent. Expanding the weight into a sum
over subsets lets us use the simultaneous hit bound for each subset.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

private theorem weighted_hits {ι β : Type} [Fintype β] (J : Finset ι)
    (P : β → ι → Prop) (p : ℝ)
    (hit : ∀ T ⊆ J, (∑ x, if ∀ i ∈ T, P x i then (1:ℝ) else 0) /
      Fintype.card β ≤ (1-p)^T.card) :
    (∑ x, ∏ i ∈ J, (1/2 : ℝ) * (1 + if P x i then 1 else 0)) /
      Fintype.card β ≤ (1-p/2)^J.card := by
  have expand (x : β) :
      (∏ i ∈ J, (1/2 : ℝ) * (1 + if P x i then 1 else 0)) =
        (1/2 : ℝ)^J.card * ∑ T ∈ J.powerset, if ∀ i ∈ T, P x i then (1:ℝ) else 0 := by
    rw [prod_mul_distrib,prod_const,prod_one_add]
    simp only [prod_ite_zero,prod_const_one]
  have collect : (∑ T ∈ J.powerset, (1-p)^T.card) = (1+(1-p))^J.card := by
    simpa only [prod_const] using
      (prod_one_add (f := fun _ : ι => 1-p) J).symm
  simp_rw [expand]
  rw [← mul_sum, mul_div_assoc, sum_comm, sum_div]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun T hT => hit T (mem_powerset.mp hT)) (by positivity)).trans ?_
  rw [collect, ← mul_pow, show (1/2 : ℝ)*(1+(1-p)) = 1-p/2 by ring]

/-- For each fixed mask, the success weight averaged over column
permutations is controlled by at least r/8 cheap signs in a single group. -/
theorem perm_survival {n m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (F : Geometry n m r) (Ω : Sample n m) :
    ∃ H : ℕ, 1 ≤ H ∧ r ≤ 8*H ∧
      (∑ σ : Equiv.Perm (Fin m), survival (rectangles F σ) Ω) /
        Fintype.card (Equiv.Perm (Fin m)) ≤
          (1 - (max 0 (1 - 2*(8*Ω.card/(n:ℝ))/m))^⌈(m:ℝ)/r⌉₊ / 2)^H := by
  obtain ⟨J,k1,many,room,disj,cheap⟩ := F.cheap_signs hr hrm hmn Ω
  let S (i : Fin F.k) := observed Ω (F.rows i)
  let P (σ : Equiv.Perm (Fin m)) (i : Fin F.k) :=
    ¬ Disjoint ((F.cols i).map σ.toEmbedding) (S i)
  let w := ⌈(m:ℝ)/r⌉₊
  let d := 8*Ω.card/(n:ℝ)
  let p := (max 0 (1 - 2*d/m))^w
  refine ⟨J.card,k1,many,le_trans ?_ (weighted_hits J P p ?_)⟩
  case refine_2 =>
    intro T sub
    have space := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right w (card_le_card sub))).trans room
    have bound := perm_all_hit (by omega : 0 < m) (by unfold d; positivity : 0 ≤ d)
      T F.cols S (fun i hi j hj => disj i (sub hi) j (sub hj))
      (fun i _ => F.width i) (fun i hi => cheap i (sub hi)) space
    refine le_trans ?_ bound
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun σ _ => ?_
    unfold P
    split_ifs <;> exact le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun σ _ => ?_
  let f (i : Fin F.k) := if Disjoint Ω (rectangles F σ i) then (1/2 : ℝ) else 1
  have nn (i) : 0 ≤ f i := by unfold f; split <;> norm_num
  have ub (i) : f i ≤ 1 := by unfold f; split <;> norm_num
  calc
    survival (rectangles F σ) Ω ≤ ∏ i ∈ J, f i := by
      change (∏ i, f i) ≤ _
      rw [← prod_sdiff (subset_univ J)]
      exact mul_le_of_le_one_left (prod_nonneg fun i _ => nn i)
        (prod_le_one (fun i _ => nn i) (fun i _ => ub i))
    _ = _ := by
      refine prod_congr rfl fun i _ => ?_
      simp only [f,rectangles,disjoint_observed,P,S]
      split_ifs <;> norm_num

end
end MatrixCompletion.Nonadaptive
