import MatrixCompletion.DeltaBase

/-! # Success weights for independent entry inclusion

Expanding the success weight over subsets of signs reduces its expectation
to probabilities of missing unions of disjoint rectangles.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

variable {n m k : ℕ} {w : Weight n m}

/-- Disjoint sets of entries give an exact product for the success weight.
This also allows entries with inclusion probability zero or one. -/
theorem independent_survival_eq (hi : Independent w) (B : Fin k → Sample n m)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (∑ Ω, w Ω * survival B Ω) = ∏ i, (1 - chance w (fun Ω => Disjoint Ω (B i))/2) := by
  obtain ⟨q,_,_,miss⟩ := hi
  let f (Ω : Sample n m) (i : Fin k) := if Disjoint Ω (B i) then (-1/2:ℝ) else 0
  let a (i : Fin k) := (-1/2:ℝ) * chance w (fun Ω => Disjoint Ω (B i))
  have expand (Ω) : survival B Ω = ∏ i, (1 + f Ω i) := by
    unfold survival
    refine prod_congr rfl fun i _ => ?_
    unfold f
    split <;> norm_num
  have term (T : Finset (Fin k)) :
      (∑ Ω, w Ω * ∏ i ∈ T, f Ω i) = ∏ i ∈ T, a i := by
    have pair : T.toSet.PairwiseDisjoint B := fun i _ j _ ne => disj i j ne
    calc
      _ = (-1/2:ℝ)^T.card * chance w (fun Ω => Disjoint Ω (T.biUnion B)) := by
        rw [chance,mul_sum]
        refine sum_congr rfl fun Ω _ => ?_
        simp only [f,prod_ite_zero,prod_const,disjoint_biUnion_right]
        split_ifs <;> simp [mul_comm]
      _ = _ := by
        unfold a
        rw [prod_mul_distrib,prod_const,miss,prod_biUnion pair]
        simp_rw [miss]
  simp_rw [expand,prod_one_add,mul_sum]
  rw [sum_comm]
  simp_rw [term]
  rw [← prod_one_add]
  refine prod_congr rfl fun i _ => ?_
  unfold a
  ring

/-- The chance of guessing all unobserved signs is exponentially small
in the expected number of missed rectangles. -/
theorem independent_survival (hw : IsLaw w) (hi : Independent w) (B : Fin k → Sample n m)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (∑ Ω, w Ω * survival B Ω) ≤ Real.exp (-(∑ i, chance w (fun Ω => Disjoint Ω (B i)))/2) := by
  rw [independent_survival_eq hi B disj, ← sum_neg_distrib, sum_div, Real.exp_sum]
  refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · have upper : chance w (fun Ω => Disjoint Ω (B i)) ≤ 1 := by
      rw [chance, ← hw.2]
      exact sum_le_sum fun Ω _ => by split <;> first | exact le_rfl | exact hw.1 Ω
    linarith only [upper]
  · linarith only [Real.add_one_le_exp (-(chance w (fun Ω => Disjoint Ω (B i)))/2)]

end
end MatrixCompletion.Nonadaptive
