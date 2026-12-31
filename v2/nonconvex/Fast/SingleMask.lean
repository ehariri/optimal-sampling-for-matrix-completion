import Fast.SumsInputs
import Fast.ConstantsRecoveryProgram
import Fast.RuntimePrimitives
import Fast.QuantizedSearch

/-!
# One event for the actual trajectory and the full recovery argument

The set good includes the tangent and initialization event, all coefficient
events on the finite deterministic index set, and all occupied-stage tests
on the actual corrected inputs. The entire product of probabilities is
taken with respect to one mask and the independent draw stream.
-/
noncomputable section
namespace Fast.SingleMask
open Finset Comparison Comparison.Canonical Recovery Gaussian Quantized
  Isometry MaskAverage Constants Duhamel MeasureTheory
open scoped Classical

variable {n r : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
  {S : MatrixCompletion.CompactSVD M r} {C μ p η δ θ : ℝ}
  {H : Type} (a : Program n r H)

/-- Lower bound under independent entry sampling and under the uniform
fixed-size law with the same marginal sampling rate. -/
def Large (p : ℝ) (E : Finset (Entry n) → Set (Seed n r)) : Prop :=
  (∀ Ω, MeasurableSet (E Ω)) ∧
  (1 - 1/(n:ℝ)^10 ≤ MaskAverage.bernoulli p (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
  ∀ m : ℕ, m ≤ n^2 → p * (n:ℝ)^2 = m →
    1 - 1/(n:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n r).real (E Ω))

def failure (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ)
    (i : Option Bool) (Ω : Finset (Entry n)) : Prop :=
  match i with
  | .none => 2 * p * Fintype.card (Entry n) < (Ω.card : ℝ)
  | .some b => bad S μ p η δ (canonicalJets M) b Ω

def guard (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ) (Ω : Finset (Entry n)) :=
  ∀ i ∈ univ, ¬ failure S μ p η δ i Ω

def good (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ)
    (Ω : Finset (Entry n)) : Set (Seed n r) :=
  {y | ∀ k, a.ok Ω p S (guard S μ p η δ) k (stream y)}

def run (S : MatrixCompletion.CompactSVD M r) (μ p η δ : ℝ)
    (Ω : Finset (Entry n)) (z : Seed n r) : Run n :=
  (data S μ p η δ Ω (a.output Ω (observe Ω (vector M)) z)).run
    (canonicalJets M) (cutoff n)


omit [NeZero n] in
theorem mean (h : Setup n r μ p C η δ θ) : 60 * Real.log n ≤ p * Fintype.card (Entry n) := by
  have hd := h.dimension
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := Windows.cutoff_le_dim hd
  rw [cutoff, Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num))] at hl
  have hh := (div_le_iff₀ h.p_pos).mp h.p_inv
  have hcard : (Fintype.card (Entry n) : ℝ) = (n:ℝ)^2 := by simp [Entry,sq]
  rw [hcard]
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  nlinarith only [hl,h₁,Real.log_nonneg hn,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]


theorem large (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) : Large p (good a S μ p η δ) := by
  have hn : 2 ≤ n := by have := h.dimension; omega
  let G := guard S μ p η δ
  let ok := fun Ω k (y : Seed n r) => a.ok Ω p S G k (stream y)
  have hm (Ω : Finset (Entry n)) : MeasurableSet {y | ∀ k, ok Ω k y} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (a.ok_measurable Ω p S G)
  have hf (i : Option Bool) (_ : i ∈ univ) :
      probability p (failure S μ p η δ i) ≤ 1/(n:ℝ)^20 := by
    cases i with
    | none => exact count_failure h.p_pos.le h.p_le (by omega) (mean h)
    | some b => exact h.bad_bound inc (Sums.inputs U h inc) b
  refine ⟨hm,?_⟩
  apply square_run_success hn h.rank_le (by simp [Entry,sq]) h.p_pos.le h.p_le
    (univ : Finset (Option Bool)) (by decide) (failure S μ p η δ) hf
    (sequenceLaw n r) ok hm (fun Ω => Gaussian.Algorithm.stages Ω p S)
  intro Ω hΩ
  refine ⟨Windows.occupied_card _ _, fun _ ht _ _ => ⟨hΩ,
      fun hh => False.elim (ht hh)⟩, fun k _ => ?_⟩
  exact adaptive_tail hn h.rank_le (a.ok Ω p S G) k
    (firstFailure_measurable (a.ok_measurable Ω p S G)) (a.risk Ω p S hΩ k)

theorem size {Ω : Finset (Entry n)} {y : Seed n r}
    (hy : y ∈ good a S μ p η δ Ω) : (Ω.card : ℝ) ≤ 2 * p * (n:ℝ)^2 := by
  have e : (Ω.card : ℝ) ≤ 2*p*Fintype.card (Entry n) :=
    le_of_not_gt ((hy 0).1 none (mem_univ _))
  simpa [Entry,sq] using e

/-- Every field of Run.Event follows on the same event, once the trajectory
satisfies the identities of the finite numerical routine. -/
theorem accepted (U : Sums.Universal C) (h : Setup n r μ p C η δ θ)
    {Ω : Finset (Entry n)} {y : Seed n r} (hy : y ∈ good a S μ p η δ Ω)
    (hcalc : Geometry S μ p δ Ω →
      Calculations (run a S μ p η δ Ω (stream y)) (Runtime.rounds n) (stream y)) :
    (run a S μ p η δ Ω (stream y)).Event := by
  obtain ⟨g,hl⟩ := of_accepted (S := S) (Q := canonicalJets M) (Ω := Ω) (μ := μ)
    (p := p) (δ := δ) (η := η) (fun b _ => (hy 0).1 (some b) (mem_univ _))
  let i := data S μ p η δ Ω (a.output Ω (observe Ω (vector M)) (stream y))
  have reg := h.regime i rfl rfl rfl
  have hg : Tests (run a S μ p η δ Ω (stream y)) S (stream y) :=
    fun k => (hy k).2
  have ok := successful (reg.parameters (canonicalJets M)) g
    (Runtime.rounds_cover (by have := h.dimension; omega)) reg.floor le_rfl (hcalc g) hg
  exact Input.run_event reg g (U.taylor n M _) hl (a.output_zero _ _ _) ok

end Fast.SingleMask
