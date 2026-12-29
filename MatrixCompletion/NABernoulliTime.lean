import MatrixCompletion.NABernoulli

/-! # Poissonizing a weighted record, and the count of distinct positions -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Sampling

variable {n m : ℕ}

private def massAt (w : Law n m) (k : ℕ) (Ω : Sample n m) : ℝ :=
  ∑ x : Fin k → Entry n m, if univ.image x = Ω then ∏ i, w.prob (x i) else 0

private theorem massOn (w : Law n m) (k : ℕ) (A : Finset (Sample n m)) :
    ∑ Ω ∈ A, massAt w k Ω =
      ∑ x : Fin k → Entry n m, if univ.image x ∈ A then ∏ i, w.prob (x i) else 0 := by
  unfold massAt
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]

private theorem poissonized_subset (t : ℝ) (w : Law n m) (s : Sample n m) :
    HasSum (fun k => ∑ Ω ∈ s.powerset, pois t k * massAt w k Ω)
      (∑ Ω ∈ s.powerset, bern (fun e => 1 - Real.exp (-t * w.prob e)) Ω) := by
  let p (e) := 1 - Real.exp (-t * w.prob e)
  have eq : (∑ Ω ∈ s.powerset, bern p Ω) = chance (bern p) (fun Ω => Disjoint Ω sᶜ) := by
    unfold chance
    trans ∑ Ω ∈ univ.filter (fun Ω => Disjoint Ω sᶜ), bern p Ω
    · congr 1
      ext Ω
      simp [disjoint_compl_right_iff]
    rw [sum_filter]
    refine sum_congr rfl fun Ω _ => ?_
    by_cases h : Disjoint Ω sᶜ <;> simp [h]
  rw [eq, bern_miss]
  simp only [p,sub_sub_cancel, ← Real.exp_sum, ← mul_sum]
  rw [show -t * (∑ e ∈ sᶜ, w.prob e) = t * (1 - ∑ e ∈ sᶜ, w.prob e) - t by ring]
  refine (hasSum_pois_pow t _).congr_fun fun k => ?_
  rw [massOn, ← iid_miss k w.prob w.mass]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : univ.image x ⊆ s <;> simp [disjoint_compl_right_iff,h]

private theorem poissonized_mask (t : ℝ) (w : Law n m) (s : Sample n m) :
    HasSum (fun k => pois t k * massAt w k s)
      (bern (fun e => 1 - Real.exp (-t * w.prob e)) s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    have h := (poissonized_subset t w s).sub
      (hasSum_sum (s := s.powerset.erase s) (fun u hu =>
        ih u (Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp (mem_erase.mp hu).2, (mem_erase.mp hu).1⟩)))
    simpa only [sum_erase_eq_sub hs, sub_sub_cancel] using h

/-- With a Poisson number of draws the range is an independent Bernoulli mask,
including entries of zero draw probability. The identity holds for every event. -/
theorem poissonized_iid (t : ℝ) (w : Law n m) (E : Sample n m → Prop) :
    HasSum (fun k => Sampling.pois t k * (∑ x : Fin k → Entry n m,
      if E (univ.image x) then ∏ i, w.prob (x i) else 0))
      (chance (bern (fun e => 1 - Real.exp (-t * w.prob e))) E) := by
  unfold chance
  rw [← sum_filter]
  refine (hasSum_sum (s := univ.filter E) (fun s _ =>
    poissonized_mask t w s)).congr_fun fun k => ?_
  rw [← mul_sum, massOn]
  simp
private theorem bern_moment (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hp' : ∀ e, p e ≤ 1) :
    ∑ Ω, bern p Ω * Real.exp (-(Ω.card : ℝ)) ≤ Real.exp ((-1/2) * ∑ e, p e) := by
  have eq : (∑ Ω, bern p Ω * Real.exp (-(Ω.card : ℝ))) =
      ∏ e, (p e * Real.exp (-1) + (1 - p e)) := by
    rw [Fintype.prod_add (fun e => p e * Real.exp (-1)) (fun e => 1 - p e)]
    refine sum_congr rfl fun Ω _ => ?_
    rw [bern,prod_mul_distrib,prod_const,← Real.exp_nat_mul]
    ring_nf
  rw [eq,mul_sum,Real.exp_sum]
  have small : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp 1]
  refine prod_le_prod (fun e _ => add_nonneg (mul_nonneg (hp e) (Real.exp_pos _).le)
    (sub_nonneg.mpr (hp' e))) fun e _ => ?_
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left small (hp e)])
    (Real.add_one_le_exp _)

/-- When the mean is eight times the desired number of distinct entries,
the chance of seeing too few decays exponentially in that number. -/
theorem bern_tail (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hp' : ∀ e, p e ≤ 1) (b : ℕ) (h : ∑ e, p e = 8*b) :
    chance (bern p) (fun Ω => Ω.card < b) ≤ Real.exp (-3*b) := by
  have bound := mul_le_mul_of_nonneg_right (bern_moment p hp hp') (Real.exp_pos (b:ℝ)).le
  rw [h, ← Real.exp_add, show -1/2 * (8*(b:ℝ)) + b = -3*b by ring, sum_mul] at bound
  refine le_trans ?_ bound
  unfold chance
  refine sum_le_sum fun Ω _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  have nn := (bern_law p hp hp').1 Ω
  split_ifs with hΩ
  · have hle : (Ω.card : ℝ) ≤ b := by exact_mod_cast hΩ.le
    exact le_mul_of_one_le_right nn (Real.one_le_exp_iff.mpr (by linarith only [hle]))
  · exact mul_nonneg nn (Real.exp_pos _).le

open Filter Topology in
/-- The expected number of positions seen by time t increases continuously
from zero to the size of the positive support. -/
theorem exists_time (w : Law n m) (b : ℕ)
    (h : 8*(b:ℝ) < ((univ.filter (fun e => 0 < w.prob e)).card:ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ (∑ e, (1 - Real.exp (-t * w.prob e))) = 8*b := by
  let f (t : ℝ) := ∑ e, (1 - Real.exp (-t * w.prob e))
  have hlim : Tendsto f atTop (𝓝 ((univ.filter (fun e => 0 < w.prob e)).card : ℝ)) := by
    have size : ((univ.filter (fun e => 0 < w.prob e)).card : ℝ) =
        ∑ e, if 0 < w.prob e then (1 : ℝ) else 0 := by
      rw [← sum_filter]; simp
    rw [size]
    refine tendsto_finset_sum _ fun e _ => ?_
    by_cases hp : 0 < w.prob e
    · rw [if_pos hp]
      have exp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)
      simpa only [Function.comp_def, id_eq,neg_mul, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub exp
    · have z := le_antisymm (le_of_not_gt hp) (w.nonneg e)
      simp [z]
  obtain ⟨t,ht,lt⟩ := ((eventually_ge_atTop 0).and (hlim.eventually (lt_mem_nhds h))).exists
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show 8*(b:ℝ) ∈ Set.Icc (f 0) (f t) from ⟨by rw [h0]; positivity,lt.le⟩)
  exact ⟨u,hu.1,he⟩

end
end MatrixCompletion.Nonadaptive
