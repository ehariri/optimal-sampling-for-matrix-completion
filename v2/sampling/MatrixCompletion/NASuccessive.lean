import MatrixCompletion.NASuccIID
import MatrixCompletion.NABernoulliTime

/-! # An independent mask dominating successive draws up to a small error

Poissonize the length of the iid record in the finite-prefix comparison.
The exceptional event is that its range has fewer than k entries.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage SuccessiveDraw
variable {n m : ℕ}

private theorem support_comparison (p : Law n m) (k : ℕ) (hk : k ≤ (active p).card)
    (E : Sample n m → Prop) (inc : Monotone E) :
    chance (successiveWeight p k) E ≤ chance (point (active p)) E := by
  have law := (successive_exists p k hk).isLaw
  rw [chance_point]
  by_cases h : E (active p)
  · rw [if_pos h, ← law.2]
    exact sum_le_sum fun S _ => by split <;> first | exact le_rfl | exact law.1 S
  · rw [if_neg h]
    refine le_of_eq (sum_eq_zero fun S _ => ?_)
    split_ifs with hs
    · by_contra ne
      have sub := (fill_support p k ∅ S ne).2.1
      rw [empty_union] at sub
      exact h (inc sub hs)
    · rfl

private theorem poisson_comparison (p : Law n m) (k : ℕ) (hk : k ≤ (active p).card)
    (t : ℝ) (ht : 0 ≤ t) (E : Sample n m → Prop) (inc : Monotone E) :
    let v := bern (fun e => 1 - Real.exp (-t * p.prob e))
    chance (successiveWeight p k) E ≤ chance v E + chance v (fun S => S.card < k) := by
  have avg := (Sampling.hasSum_pois ht).mul_right (chance (successiveWeight p k) E)
  rw [one_mul] at avg
  refine hasSum_le ?_ avg ((poissonized_iid t p E).add
    (poissonized_iid t p (fun S => S.card < k)))
  intro j
  refine (mul_le_mul_of_nonneg_left (prefix_comparison p k E hk inc j)
    (Sampling.pois_nonneg ht j)).trans_eq ?_
  rw [mul_add]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (univ.image x).card < k <;> simp [h]

/-- One independent mask, chosen without reference to the event, controls
all increasing events under k successive weighted draws. -/
theorem successive_comparison {w : Weight n m} {k : ℕ} (h : Successive w k) :
    ∃ v : Weight n m, IsLaw v ∧ Independent v ∧ cost v ≤ 8*(k:ℝ) ∧
      ∀ E : Sample n m → Prop, Monotone E →
        chance w E ≤ chance v E + Real.exp (-3*(k:ℝ)) := by
  obtain ⟨p,hk,rfl⟩ := h
  by_cases small : ((active p).card:ℝ) ≤ 8*k
  · refine ⟨point (active p), point_law _, point_independent _, ?_, ?_⟩
    · rwa [point_cost]
    · exact fun E inc => (support_comparison p k hk E inc).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  obtain ⟨t,ht,htime⟩ := exists_time p k (lt_of_not_ge small)
  let q (e : Entry n m) := 1 - Real.exp (-t * p.prob e)
  have lo (e) : 0 ≤ q e := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (p.nonneg e)))
  have hi (e) : q e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨bern q, bern_law q lo hi, bern_independent q lo hi, ?_, ?_⟩
  · rw [bern_cost]; exact htime.le
  · exact fun E inc => (poisson_comparison p k hk t ht E inc).trans
      (add_le_add le_rfl (bern_tail q lo hi k htime))

end
end MatrixCompletion.Nonadaptive
