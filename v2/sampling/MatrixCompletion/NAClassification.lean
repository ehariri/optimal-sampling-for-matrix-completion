import MatrixCompletion.NAConstruct
import MatrixCompletion.NABernoulliUpper
import MatrixCompletion.NAConverse
import MatrixCompletion.NAConfidence

/-! # Optimal Sampling for Matrix Completion

The main theorem compares nonadaptive designs with exact row and column
leverage scores. Independent entry sampling and successive weighted
sampling retain the dimension logarithm. Joint randomized patterns
attain the rank logarithm, even with a common fixed size. Deterministic
patterns require order n m entries at ranks two and above. At rank one,
a known nonzero pivot suffices for every distinct-entry experiment.

For the original constant-error iid estimates see
`MatrixCompletion.Leverage.leverage_minimax`. For the uniform-sampling
input see `MatrixCompletion.Sampling.recovery_with_replacement`.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ : ℝ}

/-- The existence statement is separate from the infimum bound. -/
theorem mask_upper (d : Model) (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ b, Feasible d n m r δ b ∧ b ≤ 2^50 * rate d n m r δ := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  by_cases one : r = 1
  · subst r
    refine ⟨_,one_feasible d hm hmn hd.le,?_⟩
    simp only [rate]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  have ej : 0 ≤ jointRate n m r δ := zero_le_one.trans (jointRate_one hr hrm hmn hd hu)
  have ee : 0 ≤ entryRate n m r δ :=
    le_min (Nat.cast_nonneg _) (zero_le_one.trans (dimRate_one hr hrm hmn hd hu))
  cases d with
  | bernoulli =>
    refine ⟨2^50 * entryRate n m r δ,⟨0,fun z hz => ?_⟩,by simp [rate,one]⟩
    obtain ⟨w,hw,hi,bnd,ok⟩ := bern_upper z hz hr hrm hmn hd hu
    exact ⟨w,hw,hi,bnd,nuclear_solves hw ok⟩
  | successive =>
    refine ⟨_,successive_feasible hr hrm hmn hd hu,?_⟩
    simp only [rate,if_neg one]
    exact mul_le_mul_of_nonneg_right (by norm_num) ee
  | joint =>
    refine ⟨_,fixed_to_joint (joint_feasible hr hrm hmn hd hu),?_⟩
    simp only [rate,if_neg one]
    exact mul_le_mul_of_nonneg_right (by norm_num) ej
  | fixed =>
    refine ⟨_,joint_feasible hr hrm hmn hd hu,?_⟩
    simp only [rate,if_neg one]
    exact mul_le_mul_of_nonneg_right (by norm_num) ej
  | deterministic =>
    refine ⟨_,full_feasible .deterministic hn hm r hd.le,?_⟩
    simp only [rate,if_neg one]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

theorem mask_minimax (d : Model) (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    rate d n m r δ / 2^20 ≤ budget d n m r δ ∧
    budget d n m r δ ≤ 2^50 * rate d n m r δ := by
  obtain ⟨b,hb,upper⟩ := mask_upper d hr hrm hmn hd hu
  have low : ∀ x ∈ {x | Feasible d n m r δ x}, rate d n m r δ / 2^20 ≤ x :=
    fun _ h => mask_lower d hr hrm hmn hd hu h
  exact ⟨le_csInf ⟨b,hb⟩ low, (csInf_le ⟨_,fun x hx => low x hx⟩ hb).trans upper⟩

/-- All ranks, including the singleton, all five distinct-entry experiments,
and the separate experiment that charges iid draws with multiplicity.
Orient the longer matrix dimension first. -/
theorem classification (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    (if n = 1 then iidMinimax n m r δ = 1 else
      dimRate n m r δ / 2^11 ≤ iidMinimax n m r δ ∧
      iidMinimax n m r δ ≤ (2^44 + 2) * dimRate n m r δ) ∧
    ∀ d : Model, rate d n m r δ / 2^20 ≤ budget d n m r δ ∧
      budget d n m r δ ≤ 2^50 * rate d n m r δ := by
  refine ⟨?_,fun d => mask_minimax d hr hrm hmn hd hu⟩
  split
  · have : r = 1 := by omega
    have : m = 1 := by omega
    subst_vars
    exact iid_singleton hd hu
  exact iid_minimax hr hrm hmn (by omega) hd hu

end
end MatrixCompletion.Nonadaptive
