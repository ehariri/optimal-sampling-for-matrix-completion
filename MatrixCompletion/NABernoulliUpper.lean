import MatrixCompletion.NABernoulliTime
import MatrixCompletion.NAAmplify
import MatrixCompletion.NAPoisTail

/-! # Independent entry sampling with prescribed confidence

Poissonizing the amplified product sampler gives independent entry indicators
with the required cost. We take a large enough mean that the loss in the
lower tail of the Poisson count is at most half the target error.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r : ℕ} {δ : ℝ}

private theorem poisson_budget (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ k : ℕ, 2^44 * dimRate n m r (δ/2) ≤ (k:ℝ) ∧
      4 * (k:ℝ) ≤ 2^50 * dimRate n m r δ ∧
      Real.log (2/δ) ≤ (2^50 * dimRate n m r δ) / 4 := by
  let D := (n:ℝ)+m
  have d : 2 ≤ D := by unfold D; exact_mod_cast (show 2 ≤ n+m by omega)
  have dp : 0 < D := by linarith
  have r1 : (1:ℝ) ≤ ↑(r*n) := by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr hn)
  have two : 2 ≤ D/δ := (le_div_iff₀ hd).mpr (by linarith)
  have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2) two
  have half : 1/2 ≤ Real.log (D/δ) := by linarith [Real.log_two_gt_d9]
  have scale : Real.log (D/δ) ≤ dimRate n m r δ :=
    le_mul_of_one_le_left (by linarith) r1
  have lh : dimRate n m r (δ/2) ≤ 2 * dimRate n m r δ := by
    have hl : Real.log (D/(δ/2)) ≤ 2 * Real.log (D/δ) := by
      rw [show D/(δ/2) = 2*(D/δ) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    unfold dimRate
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have sp := half.trans scale
  let k := ⌈2^45 * dimRate n m r δ⌉₊
  have lb : 2^45 * dimRate n m r δ ≤ (k:ℝ) := Nat.le_ceil _
  have ub : (k:ℝ) < 2^45 * dimRate n m r δ + 1 :=
    Nat.ceil_lt_add_one (by linarith only [sp])
  have main : Real.log (2/δ) ≤ dimRate n m r δ :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right d hd.le)).trans scale
  exact ⟨k, by linarith only [lb,lh], by linarith only [ub,sp], by linarith only [main,sp]⟩

/-- The expected number of observed entries is bounded by both the ambient size
and the mean number of draws before duplicate positions are discarded. -/
theorem poisson_cost (t : ℝ) (w : Law n m) :
    cost (bern (fun e => 1 - Real.exp (-t * w.prob e))) ≤ min (↑(n*m) : ℝ) t := by
  rw [bern_cost]
  apply le_min
  · calc
      _ ≤ ∑ _ : Entry n m, (1 : ℝ) := sum_le_sum fun e _ => sub_le_self _ (Real.exp_pos _).le
      _ = _ := by simp [Entry]
  · calc
      _ ≤ ∑ e, t * w.prob e := sum_le_sum fun e _ => by
        linarith only [Real.add_one_le_exp (-t * w.prob e)]
      _ = _ := by rw [← mul_sum,w.mass,mul_one]

/-- For each score profile, one fixed product of entry laws suffices for all
targets with those scores, even if some singular values are very small. -/
theorem bern_upper (z : Scores n m) (_hz : Realized r z) (hr : 0 < r)
    (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ 2^50 * entryRate n m r δ ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
        1 - δ ≤ chance w (fun Ω => UniqueRecovery Ω X) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨k,scale,budget,tail⟩ := poisson_budget hn hm hr hd hu
  let t := 2^50 * dimRate n m r δ
  have ht : 0 ≤ t := le_trans (by positivity) budget
  let P := productPlan hn hm r z
  let p (e) := 1 - Real.exp (-t * P.prob e)
  have hp (e) : 0 ≤ p e := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (P.nonneg e)))
  have hp' (e) : p e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨bern p, bern_law p hp hp', bern_independent p hp hp', ?_, ?_⟩
  · refine (poisson_cost t P).trans ?_
    unfold entryRate
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^50)]
    exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) le_rfl
  · intro X S hz
    let E (Ω : Sample n m) := UniqueRecovery Ω X
    let f (j : ℕ) := ∑ x : Fin j → Entry n m, if E (univ.image x)
      then ∏ i, P.prob (x i) else 0
    have nn (j : ℕ) : 0 ≤ f j := sum_nonneg fun _ _ => by
      split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => P.nonneg _
    have one (j : ℕ) : f j ≤ 1 := by
      refine le_trans ?_ (iid_total j P.prob P.mass).le
      exact sum_le_sum fun _ _ => by
        split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => P.nonneg _
    have amplify (j : ℕ) (hj : k ≤ j) : 1 - δ/2 ≤ f j := by
      have h := iid_confidence S hn hm hr hmn (by positivity : 0 < δ/2)
        (by linarith) (scale.trans (Nat.cast_le.mpr hj))
      rw [hz] at h
      exact h
    exact (poisson_confidence nn one hd budget tail amplify).trans
      (poissonized_iid t P E).tsum_eq.le

end
end MatrixCompletion.Nonadaptive
