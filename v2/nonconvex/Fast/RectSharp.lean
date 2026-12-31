import Fast.Sharp
import Fast.SharpCoeff
import Fast.SharpDet
import Fast.RectProbability

/-!
# A square witness for every successful physical sample
The extra mask tests are paid for before projection. No statement in this
module supplies a new draw to the algorithm at an observation-dependent time.
-/
noncomputable section
namespace Fast.Rect
open Recovery Isometry Gaussian Comparison Comparison.Canonical
open Coefficients Windows Duhamel MaskAverage Constants MeasureTheory
open MatrixCompletion (CompactSVD Incoherent)

variable {n r b : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n} {S : CompactSVD M r}
    {C μ p η δ θ : ℝ}

theorem pinned (U : Sums.Universal C) (h : Setup n r μ p C η δ θ) (inc : Incoherent S μ) :
    SharpCoeff.Pinned S p C θ (array M p (canonicalJets M) (cutoff n))
      (Sums.updates M p (canonicalJets M)) := by
  have good (a : ℝ) (k : ℕ) (ha : (a,k) ∈ casesList (vector M) S.σ (cutoff n)) :
      0 < a ∧ ‖vector M‖ ≤ a := by
    have l := (Finset.mem_filter.mp (mem_casesList.mp ha).1).2.1
    exact ⟨(norm_pos_iff.mpr (target_ne_zero S h.rank_pos)).trans_le l,l⟩
  have hμ := h.incoherence
  have hr := h.rank_pos
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hh : 0 < μ*r/n := by positivity
  constructor
  · intro a k ha Ω
    exact Sums.valid (U.taylor _ _ _) (by linarith only [U.size]) (good a k ha).1 Ω p
  · intro a k ha
    exact Sharp.frame_test (h.raw inc) hh inc hr hμ h.positive U.size U.cover
      (good a k ha).1 (good a k ha).2 (canonicalJets_agree M) k

theorem pinned_failure (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    (inc : Incoherent S μ) :
    probability p (fun Ω => ¬ SharpDet.Listed S η
      (array M p (canonicalJets M) (cutoff n)) Ω) ≤ 1/(n:ℝ)^20 :=
  (pinned U h inc).listed h.rates (by have := h.dimension; omega) h.rank_le
    le_rfl h.degree h.η_pos h.tail

def squarePath (h : Setup n r μ p C η δ θ) (M : MatrixCompletion.Mat n n)
    (Θ : Finset (Entry n)) (z : Seed n r) :=
  (Trajectory.factoredProgram p (Optimal.ready h)).output Θ (observe Θ (vector M))
    (Quantized.stream z)

theorem witness {I : Type} [Fintype I] (e : I ↪ Entry n) (f : Fin b ↪ Fin n)
    (U : Sums.Universal C) (h : Setup n r μ p C η δ θ) (inc : Incoherent S μ)
    (hc : n ≤ Fintype.card I) :
    ∃ E : Finset I → Set (Seed b r),
      (∀ Ω, MeasurableSet (E Ω)) ∧
      (1 - 1/(n:ℝ)^10 ≤ MaskAverage.bernoulli p (fun Ω => (sequenceLaw b r).real (E Ω))) ∧
      (∀ m : ℕ, m ≤ Fintype.card I → p * Fintype.card I = m →
        1 - 1/(n:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw b r).real (E Ω))) ∧
      ∀ Ω y, y ∈ E Ω → (Ω.card : ℝ) ≤ 2 * p * Fintype.card I ∧
        ∃ Θ z, RectLaw.mask e Θ = Ω ∧ RectLaw.seed f z = y ∧
          Gaussian.Recovers (vector M) μ r (squarePath h M Θ z) ∧
          SharpDet.Result S (squarePath h M Θ z) := by
  obtain ⟨E,hm,hb,hf,hg⟩ := RectLaw.transfer e f (Optimal.algorithm p (Optimal.ready h))
    U h inc (RectLaw.physical_mean h hc) _ (pinned_failure U h inc)
  refine ⟨E,hm,hb,hf,?_⟩
  intro Ω y hy
  obtain ⟨size,Θ,z,hz,hs,hΘ,he⟩ := hg Ω y hy
  exact ⟨size,Θ,z,hΘ,he,(conditional_recovery (Optimal.event U h hz)).2,
    SharpDet.accepted U h hz hs⟩

end Fast.Rect
