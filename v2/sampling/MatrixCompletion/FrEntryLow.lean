import MatrixCompletion.FrEntryLowBound

/-! # Entry converses under strict slack at every positive success level -/
namespace MatrixCompletion.Nonadaptive
open FrEntry
variable {n m r : ℕ} {α δ b : ℝ}

/-- Independent inclusion. Above the transition this gives the term
B q^(1/R) even for an unrestricted pointwise estimator. -/
theorem fr_bern_low (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 < δ) (hu : δ < 1) (ok : BlindFeasible .bernoulli n m r α δ b) :
    frBern n m r α δ / 2^30 ≤ b := by
  obtain ⟨_,v,hv,hi,costv,sol⟩ := ok
  change Independent v at hi
  have dom := independent_moment hi costv
  rw [div_le_iff₀ (by positivity),frBern]
  split
  · next regime =>
    exact regular hr hrm hmn ha hd hu hv dom (independent_compared hv hi costv) sol regime
  exact rare hr hrm hmn ha hd hu hv dom sol

/-- Successive sampling without replacement. All weights are fixed in
advance, with no lower bound on nonzero weights. -/
theorem fr_succ_low (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 < δ) (hu : δ < 1) (ok : BlindFeasible .successive n m r α δ b) :
    frSucc n m r α δ / 2^30 ≤ b := by
  obtain ⟨k,v,hv,hs,costv,sol⟩ := ok
  change Successive v k at hs
  rw [fixed_cost hv hs.fixed] at costv
  have low := count_low hr hrm hmn ha hu hs sol
  have dom := successive_moment hs costv
  rw [div_le_iff₀ (by positivity)]
  by_cases regime : -Real.log (1-δ) ≤ (r:ℝ)*n
  · exact regular hr hrm hmn ha hd hu hv dom (successive_compared hs low costv) sol regime
  rw [frSucc,frIID,if_neg regime]
  refine (min_le_right _ _).trans (max_le ?_ (rare hr hrm hmn ha hd hu hv dom sol))
  exact (low.trans costv).trans
    (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans costv) (by norm_num))

end MatrixCompletion.Nonadaptive

