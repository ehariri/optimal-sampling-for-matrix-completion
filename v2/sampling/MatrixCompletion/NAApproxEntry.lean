import MatrixCompletion.NAApproxConfidence
import MatrixCompletion.NABernoulliUpper
import MatrixCompletion.NAConstruct

/-! # Independent and successive entry sampling from score overestimates

Choose the product law from the two supplied vectors divided by α.
The same law works for every target that these vectors dominate. Both
constructions cap the cost at the total number of positions.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r : ℕ} {α δ : ℝ}

private theorem approx_poisson_budget (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ k : ℕ, 2^44 * (α * dimRate n m r (δ/2)) ≤ (k:ℝ) ∧
      4 * (k:ℝ) ≤ 2^50 * (α * dimRate n m r δ) ∧
      Real.log (2/δ) ≤ (2^50 * (α * dimRate n m r δ)) / 4 := by
  let D := (n:ℝ)+m
  have d : 2 ≤ D := by unfold D; exact_mod_cast (show 2 ≤ n+m by omega)
  have dp : 0 < D := by linarith
  have ap := zero_lt_one.trans_le ha
  have rn : (1:ℝ) ≤ ↑(r*n) := by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr (by omega))
  have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2) ((le_div_iff₀ hd).mpr
    (show 2*δ ≤ D by linarith))
  have lh : α * dimRate n m r (δ/2) ≤ 2 * (α * dimRate n m r δ) := by
    have hl : Real.log (D/(δ/2)) ≤ 2 * Real.log (D/δ) := by
      rw [show D/(δ/2) = 2*(D/δ) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    unfold dimRate
    rw [mul_left_comm 2 α, mul_left_comm 2 (↑(r*n) : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) ap.le
  have sp := one_le_mul_of_one_le_of_one_le ha (dimRate_one hr hrm hmn hd hu)
  have main : Real.log (2/δ) ≤ α * dimRate n m r δ := by
    refine (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right d hd.le)).trans ?_
    have nn := Real.log_nonneg (show 1 ≤ D/δ from
      (le_div_iff₀ hd).mpr (by linarith))
    exact (le_mul_of_one_le_left nn rn).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) nn) ha)
  let k := ⌈2^45 * (α * dimRate n m r δ)⌉₊
  have lb : 2^45 * (α * dimRate n m r δ) ≤ (k:ℝ) := Nat.le_ceil _
  have ub : (k:ℝ) < 2^45 * (α * dimRate n m r δ) + 1 :=
    Nat.ceil_lt_add_one (by linarith only [sp])
  exact ⟨k, by linarith only [lb,lh], by linarith only [ub,sp], by linarith only [main,sp]⟩

/-- Independent Bernoulli indicators have expected cost at most the smaller of
the full matrix and the Poisson intensity used for the scaled product law. -/
theorem approximate_bern_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hδ : δ ≤ 1/10)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (su : ∑ i, u i ≤ α*r) (sv : ∑ j, v j ≤ α*r) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧
      cost w ≤ min (↑(n*m) : ℝ) (2^50 * (α * dimRate n m r δ)) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
          1 - δ ≤ chance w (fun Ω => UniqueRecovery Ω X) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨k,scale,budget,tail⟩ := approx_poisson_budget hr hrm hmn ha hd hδ
  let t := 2^50 * (α * dimRate n m r δ)
  have ht : 0 ≤ t := le_trans (by positivity) budget
  let P := productPlan hn hm r (fun i => u i/α, fun j => v j/α)
  let p (e) := 1 - Real.exp (-t * P.prob e)
  have hp (e) : 0 ≤ p e := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (P.nonneg e)))
  have hp' (e) : p e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨bern p, bern_law p hp hp', bern_independent p hp hp', poisson_cost t P, ?_⟩
  intro X S hu hv
  let E (Ω : Sample n m) := UniqueRecovery Ω X
  let f (j : ℕ) := ∑ x : Fin j → Entry n m, if E (univ.image x)
    then ∏ i, P.prob (x i) else 0
  have nn (j : ℕ) : 0 ≤ f j := sum_nonneg fun _ _ => by
    split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => P.nonneg _
  have one (j : ℕ) : f j ≤ 1 := by
    refine le_trans ?_ (iid_total j P.prob P.mass).le
    exact sum_le_sum fun _ _ => by
      split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => P.nonneg _
  have amplify (j : ℕ) (hj : k ≤ j) : 1 - δ/2 ≤ f j :=
    approximate_iid_confidence S hn hm hr hmn ha u v hu hv su sv (by positivity)
      (by linarith) (scale.trans (Nat.cast_le.mpr hj))
  exact (poisson_confidence nn one hd budget tail amplify).trans
    (poissonized_iid t P E).tsum_eq.le

open private product_pos from MatrixCompletion.NAConstruct in
/-- A common number of successive draws works for every pair of upper bounds.
The product weights are positive everywhere, so a full budget covers all entries. -/
theorem approximate_successive_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hδ : δ ≤ 1/10) :
    ∃ k : ℕ, (k:ℝ) ≤ min (↑(n*m) : ℝ) (2^45 * (α * dimRate n m r δ)) ∧
      ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r →
      ∃ w : Weight n m, IsLaw w ∧ Successive w k ∧ cost w = k ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
          1 - δ ≤ chance w (fun Ω => UniqueRecovery Ω X) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  let t := ⌈2^44 * (α * dimRate n m r δ)⌉₊
  let k := min (n*m) t
  have one := one_le_mul_of_one_le_of_one_le ha (dimRate_one hr hrm hmn hd hδ)
  have nn : 0 ≤ 2^44 * (α * dimRate n m r δ) := by linarith only [one]
  refine ⟨k, le_min (Nat.cast_le.mpr (min_le_left _ _)) ?_, ?_⟩
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans
      ((Nat.ceil_lt_add_one nn).le.trans (by linarith only [one]))
  intro u v su sv
  let z : Scores n m := (fun i => u i/α, fun j => v j/α)
  let P := productPlan hn hm r z
  have hk : k ≤ (univ.filter fun e => 0 < P.prob e).card := by
    have all : (univ.filter fun e => 0 < P.prob e) = univ :=
      eq_univ_of_forall fun e => mem_filter.mpr ⟨mem_univ _,product_pos hn hm r z e⟩
    rw [all]
    simpa [Entry] using (show k ≤ n*m from min_le_left _ _)
  have law := successive_exists P k hk
  refine ⟨_,law.isLaw,law,fixed_cost law.isLaw law.fixed,?_⟩
  intro X S hu hv
  by_cases full : n*m ≤ t
  · refine (sub_le_self 1 hd.le).trans ?_
    refine law.isLaw.2.ge.trans (sum_le_sum fun Ω _ => ?_)
    by_cases hΩ : successiveWeight P k Ω = 0
    · simp [hΩ]
    have eq : Ω = univ := eq_univ_of_card Ω (by
      simpa [Entry,k,min_eq_left full] using law.fixed Ω hΩ)
    rw [if_pos (eq.symm ▸ uniqueRecovery_univ X)]
  refine le_trans ?_ (iid_le_successive P k hk (fun Ω => UniqueRecovery Ω X)
    (Sampling.uniqueRecovery_monotone X))
  have rate : 2^44 * (α * dimRate n m r δ) ≤ (k:ℝ) := by
    rw [show k = t from min_eq_right (le_of_not_ge full)]
    exact Nat.le_ceil _
  exact approximate_iid_confidence S hn hm hr hmn ha u v hu hv su sv hd hδ rate

end
end MatrixCompletion.Nonadaptive
