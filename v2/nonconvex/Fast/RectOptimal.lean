import Fast.RectRates
import Fast.RectSharp
import Fast.RectTrajectory
import Fast.RectRuntimeRate

/-!
# Optimal rectangular recovery on one physical mask

The deterministic coupling holds for every auxiliary mask and draw. We
need the existence of just one successful lift of the physical data. The
common measurable family is constructed before any tolerance is chosen.
-/
noncomputable section
namespace Fast.Rect
open Finset Recovery Gaussian Isometry MaskAverage MeasureTheory
open MatrixCompletion (CompactSVD Incoherent)
variable {a b r : ℕ} [NeZero (max a b)] {M : MatrixCompletion.Mat a b}
    {S : CompactSVD M r} {μ p C : ℝ}

theorem at_rate (U : Sums.Universal C) (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    (inc : Incoherent S μ) (hp : p ≤ 1)
    (hs : min 1 (Constants.sample C * μ * r * Real.log (2*(max a b:ℕ)) /
      (min a b:ℕ)) ≤ p) : Success S μ p := by
  rcases hp.eq_or_lt with rfl|hp'
  · exact full hn hr hμ inc
  have ha := hr.trans (frame_rank S.U S.orthU)
  have hb := hr.trans (frame_rank S.V S.orthV)
  have h := setup U.size hn hr ha hb hμ hp' hs
  let u := left a b
  let v := right a b
  have hi := padded_inc u v S ha hb (by omega) hμ inc
  obtain ⟨E,hm,hb',hf,hg⟩ := witness (pair u v) v U h hi (phys_card ha hb)
  rw [card_phys] at hf hg
  refine ⟨E,⟨hm,hb',hf⟩,?_⟩
  intro Ω y hy
  obtain ⟨size,Θ,z,hΘ,hz,hrec,hsharp⟩ := hg Ω y hy
  refine ⟨size,costs hn hr (frame_rank S.U S.orthU) (frame_rank S.V S.orthV),?_⟩
  intro B hB
  rw [observations p hB y]
  refine restrict_result u v hr hμ inc ?_ hrec hsharp
  intro k
  rw [estimate,if_neg hp'.ne,dif_pos (Optimal.ready h)]
  have hcouple := RectTrajectory.coupled_observed u v p (Optimal.ready h) Θ (vec M) z k
  rw [hΘ,hz,RectTrajectory.observations] at hcouple
  exact hcouple

/-- The constant precedes every problem parameter, including the two
dimensions, the rank and the singular values. The two conclusions use
one estimator and one distribution of the physical starting stream. -/
theorem optimal :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) [NeZero (max a b)] (M : MatrixCompletion.Mat a b)
        (S : CompactSVD M r) (μ : ℝ),
        2 ≤ max a b → 1 ≤ r → 1 ≤ μ → Incoherent S μ →
        (∀ m : ℕ, m ≤ a*b →
            min (a*b) ⌈D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ))⌉₊ ≤ m →
            Success S μ (fraction a b m)) ∧
        (∀ p : ℝ, p ≤ 1 →
            min 1 (D * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ)) ≤ p →
            Success S μ p) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨Constants.sample C, by linarith only [Constants.sample_ge C,Constants.threshold_ge C],?_⟩
  intro a b r _ M S μ hn hr hμ inc
  have ha := hr.trans (frame_rank S.U S.orthU)
  have hb := hr.trans (frame_rank S.V S.orthV)
  exact ⟨fun _ hm hs => at_rate U hn hr hμ inc (fraction_le ha hb hm)
    (count_to_rate ha hb hm hs),fun _ => at_rate U hn hr hμ inc⟩

/-- Explicit uniform law, with runtime in the realized count m and
all errors and leverage bounds on the very same event. -/
theorem uniform :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) [NeZero (max a b)] (M : MatrixCompletion.Mat a b)
        (S : CompactSVD M r) (μ : ℝ) (m : ℕ),
        2 ≤ max a b → 1 ≤ r → 1 ≤ μ → Incoherent S μ → m ≤ a*b →
        min (a*b) ⌈D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ))⌉₊ ≤ m →
        ∃ E : Finset (Phys a b) → Set (Seed b r),
          (∀ Ω, MeasurableSet (E Ω)) ∧
          (1 - 1/((max a b:ℕ):ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw b r).real (E Ω))) ∧
          ∀ Ω, Ω.card = m → ∀ y ∈ E Ω,
            let X := estimate r (fraction a b m) Ω (observed Ω (vec M)) y
            Recovers S μ X ∧ Costs a b m r (fraction a b m) := by
  obtain ⟨D,hD,h⟩ := optimal
  refine ⟨D,hD,?_⟩
  intro a b r _ M S μ m hn hr hμ inc hm hs
  obtain ⟨E,⟨hmeas,_,hfix⟩,hg⟩ := (h a b r M S μ hn hr hμ inc).1 m hm hs
  have he := fraction_eq (hr.trans (frame_rank S.U S.orthU)) (hr.trans (frame_rank S.V S.orthV)) m
  refine ⟨E,hmeas,hfix m hm he,?_⟩
  intro Ω hc y hy
  obtain ⟨_,work,ok⟩ := hg Ω y hy
  rw [hc] at work
  exact ⟨ok _ (fun x hx => by simp [observed,hx]),work⟩

end Fast.Rect
