import Fast.ConstantsRecoveryBase
import Fast.QuantizedRun

/-!
# Recovery for one mask and quantized Gaussian starting blocks

The measurable success sets refer to the original independent Gaussian
seed. Each actual update reads only the quantized version of its draw.
The same sets give the probability guarantee for both Bernoulli sampling
and a uniform subset of entries with the prescribed cardinality.
-/

open Finset Fast.Recovery Fast.Comparison Fast.Comparison.Canonical Fast.Isometry
open Fast.Gaussian Fast.Quantized Fast.MaskAverage MeasureTheory
open scoped Classical
noncomputable section
namespace Fast.Constants

variable {n r : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {C μ p η δ θ : ℝ} {Q : Jets n}

/-- The guarantees include every positive iterate, exact recovery in
the limit, and a separate finite iteration bound for each tolerance. -/
def Guarantee (M : MatrixCompletion.Mat n n) (μ p : ℝ)
    (out : Finset (Entry n) → Seed n r → ℕ → Mat n) : Prop :=
  ∃ E : Finset (Entry n) → Set (Seed n r),
    (∀ Ω, MeasurableSet (E Ω)) ∧
    (1 - 1/(n:ℝ)^10 ≤ MaskAverage.bernoulli p (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
    (∀ m : ℕ, m ≤ n^2 → p * (n:ℝ)^2 = m →
      1 - 1/(n:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
    ∀ Ω, ∀ y ∈ E Ω, Recovers (vector M) μ r (out Ω y)

section Program
variable [NeZero n] {H : Type*}

theorem Setup.program (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ)
    (t : Taylor M Q (cutoff n) C Gevrey.alpha)
    (inp : Coefficients.Inputs S μ p Gevrey.alpha C Raw.B θ (array M p Q (cutoff n)))
    (a : Program n r H)
    (hc : ∀ Ω, Geometry S μ p δ Ω → ∀ z : Seed n r,
      Calculations ((data S μ p η δ Ω (a.output Ω (observe Ω (vector M)) z)).run
        Q (cutoff n)) (cutoff n) z) :
    Guarantee M μ p (fun Ω y => a.output Ω (observe Ω (vector M)) (stream y)) := by
  apply a.recovery (S := S) (by have := h.dimension; omega) h.rank_le h.p_pos.le h.p_le
    (univ : Finset Bool) (by decide) (bad S μ p η δ Q)
    (fun b _ => h.bad_bound inc inp b)
  intro Ω hΩ z hz
  obtain ⟨g,hl⟩ := of_accepted hΩ
  exact h.deterministic t g hl (a.output_zero _ _ _) (hc Ω g z) hz

end Program

/-- At full observation the trajectory can return the input as is, with
no use of a starting block or any scale-dependent comparison. -/
theorem exact_full (inc : MatrixCompletion.Incoherent S μ) :
    Recovers (vector M) μ r (fun _ => vector M) := by
  obtain ⟨h₁,h₂⟩ := target_supported S inc 0
  refine ⟨?_, tendsto_const_nhds, ?_⟩
  · intro k hk
    refine ⟨target_rank S, h₂.leverage (Real.sqrt_nonneg _) (by norm_num),
      h₁.leverage (Real.sqrt_nonneg _) (by norm_num),?_,?_⟩
    · exact (op_le _).trans (by rw [sub_self,norm_zero]; positivity)
    · rw [sub_self,norm_zero]; positivity
  · intro ε hε _
    rw [sub_self,norm_zero]
    positivity

theorem full_guarantee (inc : MatrixCompletion.Incoherent S μ) :
    Guarantee M μ 1 (r := r) (fun Ω _ _ => observe Ω (vector M)) := by
  let E := fun Ω : Finset (Entry n) =>
    if Ω = univ then (Set.univ : Set (Seed n r)) else ∅
  have card : Fintype.card (Entry n) = n^2 := by simp [Entry,sq]
  have prob : (sequenceLaw n r).real (E univ) = 1 := by
    rw [show E univ = Set.univ by simp [E], measureReal_univ_eq_one]
  have goal : 1 - 1/(n:ℝ)^10 ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro Ω
    unfold E
    split <;> simp
  · rw [MaskAverage.bernoulli, sum_eq_single (univ : Finset (Entry n))]
    · simp [MaskAverage.weight,prob]
    · intro Ω _ hΩ
      simp [E,hΩ]
    · simp
  · intro m hm hmean
    have he : m = n^2 := by
      rw [one_mul] at hmean
      exact_mod_cast hmean.symm
    subst m
    refine goal.trans (le_of_eq ?_)
    rw [← fixed_one (I := Entry n) (m := n^2) card.ge, fixed, fixed]
    apply congrArg (fun x : ℝ => x / _)
    apply sum_congr rfl
    intro Ω hΩ
    have hΩ' : Ω = univ := Finset.eq_univ_of_card Ω ((mem_powersetCard.mp hΩ).2.trans card.symm)
    rw [hΩ',prob]
  · intro Ω y hy
    have hΩ : Ω = univ := by by_contra h; simp [E,h] at hy
    simpa only [hΩ,(Recovery.saturation (vector M)).1] using exact_full inc

end Fast.Constants
