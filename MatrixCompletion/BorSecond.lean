import MatrixCompletion.BorSecondPattern

/-! # Borel recovery from a score-compatible finite list and an independent batch

The input slots may repeat or contain extraneous candidates. Each finite
game retains only valid candidates and uses one strategy for each equality
pattern. Realized patterns and the matching slot are measurable in the data.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory BorSecond
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r N : ℕ} {p : Law n m} {z : Scores n m} {L B : ℝ}

/-- On a measurable first-stage list the entropy guarantee can be attained
by Markov kernels in the combined observed values. -/
theorem borel_second_batch (hN : 0 < N) (size : (N:ℝ) ≤ Real.exp L)
    (hL : 0 ≤ L) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (k : ℕ) (Ω : Sample n m) (F : Fin N → Mat n m → Mat n m) (hF : ∀ i, Measurable (F i)) :
    ∃ A : Sample n m → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S = z → (∃ i, F i (sampleProj Ω X) = X) →
      Real.exp (-(2*r) - L * Real.exp (-(k:ℝ)/B)) ≤
        ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
          (A (univ.image x)).success (Ω ∪ univ.image x) X := by
  let U (Y : Mat n m) (i : Fin N) := F i (sampleProj Ω Y)
  have mU (i) : Measurable (fun Y => U Y i) := (hF i).comp (measurable_projection Ω)
  let H (c : Pattern n m N) := (univ.image (rep r z c)).filter
    (fun X => ∃ S : CompactSVD X r, scores S = z)
  have profile (c : Pattern n m N) : InProfile r z (H c) :=
    fun X hx => (mem_filter.mp hx).2
  have cap (c : Pattern n m N) : Real.log (H c).card ≤ L := by
    rcases (H c).eq_empty_or_nonempty with e | ne
    · simpa [e] using hL
    have pos : (0:ℝ) < (H c).card := by exact_mod_cast card_pos.mpr ne
    have count : (H c).card ≤ N := by
      unfold H
      exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
    exact (Real.log_le_iff_le_exp pos).mpr ((Nat.cast_le.mpr count).trans size)
  choose D game using fun c => second_batch_exp (profile c) hr hB dom hL (cap c) k
  choose A cover using fun T => transport r z hN U mU D T
  refine ⟨A,?_⟩
  rintro X S hs ⟨i,hi⟩
  let c := pattern r z (U X)
  let Z := rep r z c i
  have true_slot : U X i = X := hi
  have member : Z ∈ H c := by
    have hv : ∃ V : CompactSVD (U X i) r, scores V = z := by
      rw [true_slot]
      exact ⟨S,hs⟩
    obtain ⟨V,hv⟩ := hv
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),valid (U X) i V hv⟩
  have nest (T W : Sample n m) (sub : T ⊆ W) :
      sampleProj T (sampleProj W X) = sampleProj T X := by
    ext a b
    by_cases hx : (a,b) ∈ T
    · simp [sampleProj,hx,sub hx]
    · simp [sampleProj,hx]
  refine (game c Z member).trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun t _ => p.nonneg (x t)))
  let T := univ.image x
  let Y := sampleProj (Ω ∪ T) X
  have same : U Y = U X := by
    funext j
    unfold U Y
    rw [nest Ω _ subset_union_left]
  have hit : sampleProj T (U Y i) = sampleProj T Y := by
    rw [same,true_slot]
    exact (nest T _ subset_union_right).symm
  have bound := cover T Y i hit
  dsimp only at bound
  rw [same,true_slot] at bound
  exact bound

end
end MatrixCompletion.Nonadaptive
