import Fast.SingleMask
import Fast.Trajectory
import Fast.Runtime

/-!
# End-to-end recovery, including the numerical trajectory

The inputs to estimate are the dimensions, the known sampling probability,
the mask, an array of observed values and independent standard Gaussian
numbers. The unobserved entries are irrelevant. The true target and its
singular decomposition enter only the proof.

The numerical round parameter is ceil(log₂ n). The higher Taylor cutoff
is used only in analysis. No unknown spectral parameter enters either.
-/
noncomputable section
namespace Fast.Optimal
open Finset Comparison Comparison.Canonical Recovery Gaussian Quantized
  Isometry MaskAverage Constants Duhamel MeasureTheory SingleMask
open scoped Classical

variable {n r : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
  {S : MatrixCompletion.CompactSVD M r} {C μ p η δ θ : ℝ}

abbrev Ready (n r : ℕ) := Numerics.Setup n r (Runtime.rounds n)

def algorithm (p : ℝ) (h : Ready n r) :=
  Trajectory.factoredProgram p h

/-- The fallback outside the parameter range is never used in the
sparse theorem. The p = 1 branch covers every saturation case. -/
def estimate (r : ℕ) (p : ℝ) (Ω : Finset (Entry n)) (B : Mat n)
    (y : Seed n r) : ℕ → Mat n :=
  if p = 1 then fun _ => observe Ω B
  else if h : Ready n r then (algorithm p h).output Ω B (stream y)
  else fun _ => 0

theorem factorized (p : ℝ) (h : Ready n r) (Ω : Finset (Entry n))
    (B : Mat n) (z : Seed n r) :
    (algorithm p h).output Ω B z = (Trajectory.program p h).output Ω B z :=
  Trajectory.factored_output p h Ω B z


/-- Equality of the observed values suffices pathwise, including on
failure paths. -/
theorem observations (p : ℝ) {Ω : Finset (Entry n)} {B B' : Mat n}
    (hb : ∀ e ∈ Ω, B e = B' e) (y : Seed n r) :
    estimate r p Ω B y = estimate r p Ω B' y := by
  unfold estimate
  split_ifs with h₁ h₂
  · rw [Trajectory.observed_equal Ω hb]
  · rw [factorized,factorized]
    exact Trajectory.output_eq p h₂ (Trajectory.choices n r _) hb _
  · rfl

omit [NeZero n] in
theorem ready (h : Setup n r μ p C η δ θ) : Ready n r :=
  { h.numerics with powers := Runtime.rounds_cover (by have := h.dimension; omega) }

theorem calculations (h : Ready n r) {Ω : Finset (Entry n)} (g : Geometry S μ p δ Ω)
    (η : ℝ) (z : Seed n r) :
    Calculations (SingleMask.run (algorithm p h) S μ p η δ Ω z) (Runtime.rounds n) z := by
  exact Trajectory.factored_calculations h g η (canonicalJets M) (cutoff n) z

/-- All fields of Run.Event for the concrete two-factor trajectory. -/
theorem event (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    {Ω : Finset (Entry n)} {y : Seed n r}
    (hy : y ∈ good (algorithm p (ready h)) S μ p η δ Ω) :
    (SingleMask.run (algorithm p (ready h)) S μ p η δ Ω (stream y)).Event :=
  SingleMask.accepted _ U h hy (fun g => calculations _ g _ _)


theorem joint (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) :
    let A := algorithm p (ready h)
    let E := good A S μ p η δ
    Large p E ∧ ∀ Ω, ∀ y ∈ E Ω,
      (Ω.card : ℝ) ≤ 2*p*(n:ℝ)^2 ∧
      (SingleMask.run A S μ p η δ Ω (stream y)).Event :=
  ⟨SingleMask.large _ U h inc, fun _ _ hy =>
    ⟨SingleMask.size _ hy, event U h hy⟩⟩

/-- Accuracy is simultaneous over all tolerances. The mask count and
recovery statements hold on the very same high-probability event. -/
def Success (M : MatrixCompletion.Mat n n) (r : ℕ) (μ p : ℝ) :=
  ∃ E : Finset (Entry n) → Set (Seed n r), Large p E ∧
    ∀ Ω, ∀ y ∈ E Ω, (Ω.card : ℝ) ≤ 2*p*(n:ℝ)^2 ∧
      Recovers (vector M) μ r (estimate r p Ω (observe Ω (vector M)) y)


theorem full (inc : MatrixCompletion.Incoherent S μ) : Success M r μ 1 := by
  obtain ⟨E,hm,hb,hf,hr⟩ := Constants.full_guarantee inc
  refine ⟨E,⟨hm,hb,hf⟩,fun Ω y hy => ⟨?_,?_⟩⟩
  · have h : (Ω.card : ℝ) ≤ (n:ℝ)^2 := by
      have : Ω.card ≤ n^2 := by simpa [Entry,sq] using Finset.card_le_univ Ω
      exact_mod_cast this
    nlinarith [sq_nonneg (n:ℝ)]
  · simpa only [estimate, if_true, Trajectory.observed_twice] using hr Ω y hy

theorem sparse (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) : Success M r μ p := by
  by_cases hp : p = 1
  · subst p; exact full inc
  let A := algorithm p (ready h)
  obtain ⟨hl,he⟩ := joint U h inc
  refine ⟨good A S μ p η δ,hl,?_⟩
  intro Ω y hy
  obtain ⟨hsize, hrun⟩ := he Ω y hy
  refine ⟨hsize,?_⟩
  rw [estimate,if_neg hp,dif_pos (ready h)]
  exact (conditional_recovery hrun).2

end Fast.Optimal
