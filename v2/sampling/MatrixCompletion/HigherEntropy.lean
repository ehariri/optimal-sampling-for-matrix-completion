import MatrixCompletion.HigherEntropyBatch
import MatrixCompletion.CutIID

/-! # A single randomized decoder for the second batch

The fractional Hall theorem needs the information bound only for uniform
priors over sublists. This removes the need for a general minimax theorem.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory Entropy
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m} {B : ℝ}

open private complete_atoms from MatrixCompletion.CutDecoder in
theorem finite_decoder {w : Weight n m} {q : ℝ} (hw : IsLaw w) (hq : 0 ≤ q)
    (cut : ∀ G ⊆ F, q * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X ∈ F,
      q ≤ ∑ Ω, w Ω * (A Ω (sampleProj Ω X) : Measure (Mat n m)).real {X} := by
  obtain ⟨a,nn,success,cap⟩ := cut_finite F w q hw hq cut
  have fiber (Ω : Sample n m) (Y : Mat n m) :
      ∃ P : ProbabilityMeasure (Mat n m), ∀ X, sampleProj Ω X = Y →
        a X Ω ≤ w Ω * (P : Measure (Mat n m)).real {X} := by
    rcases (hw.1 Ω).eq_or_lt with h|h
    · refine ⟨⟨Measure.dirac 0, inferInstance⟩, fun X hx => ?_⟩
      rw [← h, zero_mul]
      simpa [← h] using cap Ω Y {X} (by simpa using hx)
    let f := fun X => if sampleProj Ω X = Y then a X Ω / w Ω else 0
    have pos (X) : 0 ≤ f X := by
      unfold f
      exact ite_nonneg (div_nonneg (nn X Ω) h.le) le_rfl
    have budget (G : Finset (Mat n m)) : ∑ X ∈ G, f X ≤ 1 := by
      unfold f
      rw [← sum_filter, ← sum_div, div_le_one h]
      exact cap Ω Y _ fun _ hX => (mem_filter.mp hX).2
    obtain ⟨P, cover⟩ := complete_atoms f pos budget
    refine ⟨P, fun X hx => (div_le_iff₀' h).mp ?_⟩
    simpa [f, hx] using cover X
  choose A cover using fiber
  exact ⟨A,fun X hX => (success X hX).trans (sum_le_sum fun Ω _ => cover Ω _ X rfl)⟩

/- For a finite list of common-score targets, a common rule for the next
batch attains the stated success probability on every target in the list. -/
open private iid_cut_mask from MatrixCompletion.CutIID in
theorem second_batch (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X ∈ F,
      gain r B k F ≤ ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
        (A (univ.image x) (sampleProj (univ.image x) X) : Measure (Mat n m)).real {X} := by
  obtain ⟨w,hw,avg⟩ := iid_cut_mask p k
  have cut (G : Finset (Mat n m)) (sub : G ⊆ F) :
      gain r B k F * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card := by
    rw [avg (fun Ω => ((G.image (sampleProj Ω)).card:ℝ)),mul_comm]
    refine le_trans ?_ (list_gain (F:=G) (fun X hx => h X (sub hx)) hr hB dom k)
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

theorem second_batch_exp (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    {L : ℝ} (hL : 0 ≤ L) (size : Real.log F.card ≤ L) (k : ℕ) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X ∈ F,
      Real.exp (-(2*r) - L * Real.exp (-(k:ℝ)/(B))) ≤
        ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
          (A (univ.image x) (sampleProj (univ.image x) X) : Measure (Mat n m)).real {X} := by
  obtain ⟨A,ha⟩ := second_batch h hr hB dom k
  refine ⟨A,fun X hx => le_trans (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) (ha X hx)⟩
  have decay_le : decay B ≤ Real.exp (-1/(B)) := by
    rw [decay,sub_eq_add_neg,add_comm,← neg_div]
    exact Real.add_one_le_exp _
  rw [mul_comm L]
  have pow := pow_le_pow_left₀ (decay_nn hB) decay_le k
  rw [← Real.exp_nat_mul,← mul_div_assoc,mul_neg_one] at pow
  exact (mul_le_mul_of_nonneg_left (show Real.log F.card - 2*r ≤ L by
    linarith [Nat.cast_nonneg (α:=ℝ) r]) (pow_nonneg (decay_nn hB) k)).trans
      (mul_le_mul_of_nonneg_right pow hL)

end
end MatrixCompletion.Nonadaptive
