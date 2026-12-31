import Fast.RectOptimal
import Fast.RectRuntimeRun

/-!
# The rectangular theorem for the physical implementation

All quantifiers over time, accuracy and the unobserved part of the
input follow the choice of one measurable event. The recurrence uses
no unknown threshold, coherence, spectral data or auxiliary samples.
-/
noncomputable section
namespace Fast.Rect
open Gaussian Isometry RectRuntime
open MatrixCompletion (CompactSVD Incoherent)
variable {a b r : ℕ} {M : MatrixCompletion.Mat a b}
    {S : CompactSVD M r} {μ p C : ℝ}

/-- The sequence obtained by reading the physical buffer. -/
def compute (r : ℕ) (p : ℝ) (Ω : Finset (Phys a b)) (B : ArrayM a b)
    (y : Seed b r) (k : ℕ) : ArrayM a b :=
  if p = 1 then observed Ω B else RectTrajectory.readout (run p Ω B y k).value

def Physical (S : CompactSVD M r) (μ p : ℝ) : Prop :=
  ∃ E : Finset (Phys a b) → Set (Seed b r), Large a b r p E ∧
    ∀ Ω y, y ∈ E Ω → (Ω.card : ℝ) ≤ 2*p*(a*b:ℕ) ∧
      ∀ B : ArrayM a b, (∀ x ∈ Ω, B x = vec M x) →
        Recovers S μ (compute r p Ω B y) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ‖value (execute p Ω B y ε).1 - vec M‖ ≤ ε * ‖vec M‖ ∧
          ((execute p Ω B y ε).2 : ℝ) ≤ 24002400 * ((Ω.card:ℝ)*r+max a b*(r:ℝ)^2) *
            Real.log (2*(max a b:ℕ)) * Real.log (2*r/ε) ∧
          storage a b Ω.card r p ≤ 512*(Ω.card+max a b*r)

variable [NeZero (max a b)]

theorem compute_eq (hrun : p = 1 ∨ Optimal.Ready (max a b) r)
    (Ω : Finset (Phys a b)) (B : ArrayM a b) (y : Seed b r) :
    compute r p Ω B y = estimate r p Ω B y := by
  funext k
  by_cases hp : p = 1
  · rw [compute,if_pos hp,estimate,if_pos hp]
  rw [compute,if_neg hp,run_spec,estimate,if_neg hp,dif_pos (hrun.resolve_left hp),
    RectTrajectory.output_eq_readout]

theorem physical_at_rate (U : Sums.Universal C) (hn : 2 ≤ max a b) (hr : 1 ≤ r)
    (hμ : 1 ≤ μ) (inc : Incoherent S μ) (hp : p ≤ 1)
    (hs : min 1 (Constants.sample C * μ * r * Real.log (2*(max a b:ℕ)) /
      (min a b:ℕ)) ≤ p) : Physical S μ p := by
  have hrun : p = 1 ∨ Optimal.Ready (max a b) r := by
    rcases hp.eq_or_lt with he|hl
    · exact Or.inl he
    exact Or.inr (Optimal.ready (setup U.size hn hr
      (hr.trans (frame_rank S.U S.orthU)) (hr.trans (frame_rank S.V S.orthV)) hμ hl hs))
  obtain ⟨E,hE,h⟩ := at_rate U hn hr hμ inc hp hs
  refine ⟨E,hE,?_⟩
  intro Ω y hy
  obtain ⟨hsize,hc,hrec⟩ := h Ω y hy
  refine ⟨hsize,?_⟩
  intro B hB
  rw [compute_eq hrun]
  exact ⟨hrec B hB,fun _ he he' => execute_spec p Ω B y hrun hc (hrec B hB) he he'⟩

theorem physical_optimal :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) (M : MatrixCompletion.Mat a b)
        (S : CompactSVD M r) (μ : ℝ),
        2 ≤ max a b → 1 ≤ r → 1 ≤ μ → Incoherent S μ →
        (∀ m : ℕ, m ≤ a*b →
            min (a*b) ⌈D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ))⌉₊ ≤ m →
            Physical S μ (fraction a b m)) ∧
        (∀ p : ℝ, p ≤ 1 →
            min 1 (D * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ)) ≤ p →
            Physical S μ p) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨Constants.sample C, by linarith only [Constants.sample_ge C,Constants.threshold_ge C],?_⟩
  intro a b r M S μ hn hr hμ inc
  haveI : NeZero (max a b) := ⟨by omega⟩
  have ha := hr.trans (frame_rank S.U S.orthU)
  have hb := hr.trans (frame_rank S.V S.orthV)
  exact ⟨fun _ hm hs => physical_at_rate U hn hr hμ inc (fraction_le ha hb hm)
    (count_to_rate ha hb hm hs),fun _ => physical_at_rate U hn hr hμ inc⟩

theorem square :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (n r : ℕ) (M : MatrixCompletion.Mat n n)
        (S : CompactSVD M r) (μ : ℝ),
        2 ≤ n → 1 ≤ r → 1 ≤ μ → Incoherent S μ →
        (∀ m : ℕ, m ≤ n*n →
            min (n*n) ⌈D * μ * n * r * Real.log (2*n)⌉₊ ≤ m →
            Physical S μ (fraction n n m)) ∧
        (∀ p : ℝ, p ≤ 1 →
            min 1 (D * μ * r * Real.log (2*n) / n) ≤ p →
            Physical S μ p) := by
  obtain ⟨D,hD,h⟩ := physical_optimal
  refine ⟨D,hD,?_⟩
  intro n r M S μ hn hr hμ inc
  simpa only [max_self,min_self] using h n n r M S μ (by simpa using hn) hr hμ inc

end Fast.Rect
