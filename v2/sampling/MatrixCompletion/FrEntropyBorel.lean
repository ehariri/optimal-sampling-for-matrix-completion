import MatrixCompletion.FrEntropyGain
import MatrixCompletion.FrEntropyPattern
import MatrixCompletion.CutIID

/-! # A single randomized decoder for the second batch

The fractional Hall theorem needs the information bound only for uniform
priors over sublists. This removes the need for a general minimax theorem.
-/
namespace MatrixCompletion.Nonadaptive.FrEntropy
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory Entropy
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m} {B : ℝ}

/- For a finite list of targets with common score bounds, a common rule for the next
batch attains the stated success probability on every target in the list. -/
open private iid_cut_mask from MatrixCompletion.CutIID in
theorem second_batch (h : Bounded r z F) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X ∈ F,
      gainBound r B k F ≤ ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
        (A (univ.image x) (sampleProj (univ.image x) X) : Measure (Mat n m)).real {X} := by
  obtain ⟨w,hw,avg⟩ := iid_cut_mask p k
  have cut (G : Finset (Mat n m)) (sub : G ⊆ F) :
      gainBound r B k F * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card := by
    rw [avg (fun Ω => ((G.image (sampleProj Ω)).card:ℝ)),mul_comm]
    refine le_trans ?_ (FrEntropy.list_gain (F:=G) (fun X hx => h X (sub hx)) hr hn hmn hB dom k)
    rcases G.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    have gp := card_pos.mpr ne
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) (by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (card_le_card sub))) _)
      (pow_nonneg (decay_nn hB) _)
  obtain ⟨A,ha⟩ := finite_decoder hw (Real.exp_pos _).le cut
  refine ⟨A,fun X hx => ?_⟩
  simpa only [avg] using ha X hx

theorem second_batch_exp (h : Bounded r z F) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    {L : ℝ} (hL : 0 ≤ L) (size : Real.log F.card ≤ L) (k : ℕ) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X ∈ F,
      Real.exp (-(overhead n r) - L * Real.exp (-(k:ℝ)/(B))) ≤
        ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
          (A (univ.image x) (sampleProj (univ.image x) X) : Measure (Mat n m)).real {X} := by
  obtain ⟨A,ha⟩ := FrEntropy.second_batch h hr hn hmn hB dom k
  refine ⟨A,fun X hx => le_trans (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) (ha X hx)⟩
  have decay_le : decay B ≤ Real.exp (-1/(B)) := by
    rw [decay,sub_eq_add_neg,add_comm,← neg_div]
    exact Real.add_one_le_exp _
  rw [mul_comm L]
  have pow := pow_le_pow_left₀ (decay_nn hB) decay_le k
  rw [← Real.exp_nat_mul,← mul_div_assoc,mul_neg_one] at pow
  exact (mul_le_mul_of_nonneg_left (show Real.log F.card - overhead n r ≤ L by
    exact (sub_le_self _ (by unfold overhead; have l := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn); positivity)).trans size) (pow_nonneg (decay_nn hB) k)).trans
      (mul_le_mul_of_nonneg_right pow hL)

open FrPattern
variable {N : ℕ} {L : ℝ}

/-- On a measurable first-stage list the entropy guarantee can be attained
by Markov kernels in the combined observed values. -/
theorem borel_second_batch (hN : 0 < N) (size : (N:ℝ) ≤ Real.exp L)
    (hL : 0 ≤ L) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (k : ℕ) (Ω : Sample n m) (F : Fin N → Mat n m → Mat n m) (hF : ∀ i, Measurable (F i)) :
    ∃ A : Sample n m → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S ≤ z → (∃ i, F i (sampleProj Ω X) = X) →
      Real.exp (-(overhead n r) - L * Real.exp (-(k:ℝ)/B)) ≤
        ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
          (A (univ.image x)).success (Ω ∪ univ.image x) X := by
  let U (Y : Mat n m) (i : Fin N) := F i (sampleProj Ω Y)
  have mU (i) : Measurable (fun Y => U Y i) := (hF i).comp (measurable_projection Ω)
  let H (c : Pattern n m N) := (univ.image (rep r z c)).filter
    (fun X => ∃ S : CompactSVD X r, scores S ≤ z)
  have profile (c : Pattern n m N) : Bounded r z (H c) :=
    fun X hx => (mem_filter.mp hx).2
  have cap (c : Pattern n m N) : Real.log (H c).card ≤ L := by
    rcases (H c).eq_empty_or_nonempty with e | ne
    · simpa [e] using hL
    have pos : (0:ℝ) < (H c).card := by exact_mod_cast card_pos.mpr ne
    have count : (H c).card ≤ N := by
      unfold H
      exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
    exact (Real.log_le_iff_le_exp pos).mpr ((Nat.cast_le.mpr count).trans size)
  choose D game using fun c => FrEntropy.second_batch_exp (profile c) hr hn hmn hB dom hL (cap c) k
  choose A cover using fun T => transport r z hN U mU D T
  refine ⟨A,?_⟩
  rintro X S hs ⟨i,hi⟩
  let c := pattern r z (U X)
  let Z := rep r z c i
  have true_slot : U X i = X := hi
  have member : Z ∈ H c := by
    have hv : ∃ V : CompactSVD (U X i) r, scores V ≤ z := by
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
end MatrixCompletion.Nonadaptive.FrEntropy
