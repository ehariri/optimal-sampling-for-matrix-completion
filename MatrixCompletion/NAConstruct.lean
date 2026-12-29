import MatrixCompletion.NAClass
import MatrixCompletion.NAPad
import MatrixCompletion.NACross
import MatrixCompletion.NAAmplify
import MatrixCompletion.NASuccIID

/-! # Common sizes for cross sampling and successive entry sampling -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ : ℝ}

theorem joint_feasible (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    Feasible .fixed n m r δ (32 * jointRate n m r δ) := by
  let b := 32 * jointRate n m r δ
  let k := min (n*m) ⌊b⌋₊
  have nn : 0 ≤ b := by
    have := jointRate_one hr hrm hmn hd hu
    dsimp [b]; linarith
  refine ⟨k,?_⟩
  intro z hz
  obtain ⟨w,hw,bnd,good⟩ := joint_upper hr hrm hmn hd hu z hz
  have bound (Ω : Sample n m) (hne : w Ω ≠ 0) : Ω.card ≤ k := by
    refine le_min ?_ (Nat.le_floor (bnd Ω hne))
    simpa [Entry] using card_le_univ Ω
  obtain ⟨v,hv,fixed,dom⟩ := pad hw (min_le_left _ _) bound
  refine ⟨v,hv,fixed,?_,rank_solves hv ?_⟩
  · rw [fixed_cost hv fixed]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le nn)
  · intro X S eq
    exact (good X S eq).trans (dom _ (sameRank_mono r X))

theorem fixed_to_joint {b : ℝ} (h : Feasible .fixed n m r δ b) :
    Feasible .joint n m r δ b := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨w,hw,_,cost,good⟩ := h z hz
  exact ⟨w,hw,trivial,cost,good⟩

private theorem product_pos (hn : 0 < n) (hm : 0 < m) (r : ℕ) (z : Scores n m)
    (e : Entry n m) : 0 < (productPlan hn hm r z).prob e := by
  have marginal_pos {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : 0 < marginal r u i := by
    have a : 0 < counts r u i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have t : 0 < total (counts r u) :=
      a.trans_le (single_le_sum (f := counts r u) (fun _ _ => Nat.zero_le _) (mem_univ _))
    unfold marginal
    positivity
  exact mul_pos (marginal_pos _ _) (marginal_pos _ _)

/-- A fixed number of distinct positions, sampled by the usual successive
weighted rule. The product weights use the oracle alone. -/
theorem successive_feasible (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    Feasible .successive n m r δ (2^45 * entryRate n m r δ) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  let t := ⌈2^44 * dimRate n m r δ⌉₊
  let k := min (n*m) t
  have one := dimRate_one hr hrm hmn hd hu
  have bd : (k:ℝ) ≤ 2^45 * entryRate n m r δ := by
    unfold entryRate
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^45)]
    apply le_min
    · exact (Nat.cast_le.mpr (min_le_left _ _)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    · have nn : 0 ≤ 2^44 * dimRate n m r δ := by linarith only [one]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans
        ((Nat.ceil_lt_add_one nn).le.trans (by linarith only [one]))
  refine ⟨k,fun z _ => ?_⟩
  by_cases full : n*m ≤ t
  · have h : (univ : Sample n m).card = k := by simp [k,Entry,min_eq_left full]
    refine ⟨point univ,point_law _,h ▸ point_successive hn hm _,?_,full_solves r hd.le z⟩
    rw [point_cost,h]
    exact bd
  let p := productPlan hn hm r z
  have hk : k ≤ (univ.filter fun e => 0 < p.prob e).card := by
    have all : (univ.filter fun e => 0 < p.prob e) = univ :=
      eq_univ_of_forall fun e => mem_filter.mpr ⟨mem_univ _,product_pos hn hm r z e⟩
    rw [all]
    simpa [Entry] using (show k ≤ n*m from min_le_left _ _)
  have law := successive_exists p k hk
  refine ⟨_,law.isLaw,law, (fixed_cost law.isLaw law.fixed).trans_le bd,
    nuclear_solves law.isLaw ?_⟩
  intro X S eq
  refine le_trans ?_ (iid_le_successive p k hk (fun Ω => UniqueRecovery Ω X)
    (Sampling.uniqueRecovery_monotone X))
  have rate : 2^44 * dimRate n m r δ ≤ (k:ℝ) := by
    rw [show k = t from min_eq_right (le_of_not_ge full)]
    exact Nat.le_ceil _
  simpa only [p,eq] using iid_confidence S hn hm hr hmn hd hu rate

end
end MatrixCompletion.Nonadaptive
