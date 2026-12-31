import Fast.GaussianEnvelope
import Fast.NumericsOccupied

/-!
# Causal Gaussian tests on occupied stages

An implementation may store factors and a small core as state. Its
initialization and updates read only the mask, the observed entries,
the previous state, the stage index and the current draw. The deterministic
iteration data, such as the sampling rate, can be fixed parameters of
the implementation. Measurability is only required of the update and
readout, without any regularity assumptions on their proofs of accuracy.
-/

open Fast.Recovery Fast.Numerics Fast.MaskAverage Fast.Isometry MeasureTheory
noncomputable section
namespace Fast.Gaussian

variable {n r : ℕ} {H : Type*} [MeasurableSpace H]

structure Algorithm (n r : ℕ) (H : Type*) [MeasurableSpace H] where
  init : Finset (Entry n) → Mat n → H
  estimate : H → Mat n
  zero : ∀ Ω B, estimate (init Ω B) = 0
  update : Finset (Entry n) → Mat n → ℕ → H × Draw n r → H
  read : Measurable estimate
  step : ∀ Ω B k, Measurable (update Ω B k)

theorem continuous_action : Continuous (action (n := n)) := by
  have h : LipschitzWith 1 (action (n := n)) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [dist_eq_norm, dist_eq_norm, ← action_sub, NNReal.coe_one, one_mul]
    exact op_le (X-Y)
  exact h.continuous

namespace Algorithm

variable (a : Algorithm n r H) (Ω : Finset (Entry n)) (B : Mat n)

def state (y : Seed n r) : ℕ → H
  | 0 => a.init Ω B
  | k+1 => a.update Ω B k (state y k, y k)

def output (y : Seed n r) (k : ℕ) := a.estimate (a.state Ω B y k)

theorem output_zero (y : Seed n r) : a.output Ω B y 0 = 0 := a.zero Ω B

theorem state_measurable (k : ℕ) : Measurable (fun y => a.state Ω B y k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact (a.step Ω B k).comp (ih.prodMk (measurable_pi_apply k))

theorem state_past {k : ℕ} {y z : Seed n r} (h : ∀ i < k, y i = z i) :
    a.state Ω B y k = a.state Ω B z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state, state, ih (fun i hi => h _ (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self _)]

variable [NeZero n] (p : ℝ)

/-- The normalized matrix after the sparse residual correction. -/
def input (k : ℕ) (y : Seed n r) : Sq n :=
  (Windows.step (initial p B) k)⁻¹ • action (correction Ω p B (a.output Ω B y k))

theorem input_measurable (k : ℕ) : Measurable (a.input Ω B p k) := by
  have h : Continuous (fun X => correction Ω p B X) :=
    continuous_id.add (continuous_const.smul (continuous_const.sub (observe Ω).continuous))
  exact measurable_const.smul ((continuous_action.comp h).measurable.comp
    (a.read.comp (a.state_measurable Ω B k)))

theorem input_past {k : ℕ} {y z : Seed n r} (h : ∀ i < k, y i = z i) :
    a.input Ω B p k y = a.input Ω B p k z := by
  unfold input output
  rw [a.state_past Ω B h]

variable {M : MatrixCompletion.Mat n n} (S : MatrixCompletion.CompactSVD M r)

def stages (Ω : Finset (Entry n)) (p : ℝ) (S : MatrixCompletion.CompactSVD M r) :=
  Windows.occupied S.σ (initial p (observe Ω (vector M)))

def ok (guard : Finset (Entry n) → Prop) (k : ℕ) (y : Seed n r) : Prop :=
  guard Ω ∧ (k ∈ stages Ω p S →
    Pass (a.input Ω (observe Ω (vector M)) p k y) (y k))

theorem ok_measurable (guard : Finset (Entry n) → Prop) (k : ℕ) :
    MeasurableSet {y | a.ok Ω p S guard k y} := by
  by_cases h : guard Ω
  · by_cases hs : k ∈ stages Ω p S
    · simp only [ok, h, hs, true_and, true_implies]
      have hm : Measurable (fun y : Seed n r => y k) := measurable_pi_apply k
      have h := hm.prodMk (a.input_measurable Ω (observe Ω (vector M)) p k)
      exact pass_measurable.preimage h
    · simp [ok, h, hs]
  · simp [ok, h]

theorem risk {guard : Finset (Entry n) → Prop} (hg : guard Ω) (k : ℕ) :
    AtRisk (a.ok Ω p S guard) k := by
  intro y _
  let B := observe Ω (vector M)
  let Y := a.input Ω B p k y
  by_cases h : ∃ b : Band Y r, Ordered b
  · obtain ⟨b,hb⟩ := h
    refine ⟨b.V,b.right,fun z hp _ hgood => ⟨hg, fun _ => ?_⟩⟩
    rw [← a.input_past Ω B p hp]
    exact fun _ => ⟨b,hb,hgood⟩
  · refine ⟨Isometry.frame S.V, frame_isometry _ S.orthV,
      fun z hp _ _ => ⟨hg, fun _ => ?_⟩⟩
    rw [← a.input_past Ω B p hp]
    exact fun hh => False.elim (h hh)


/-- A measurable subset of successful seeds. -/
def accepted (guard : Finset (Entry n) → Prop) : Set (Seed n r) :=
  {y | ∀ i, a.ok Ω p S guard i y}

theorem accepted_measurable (guard : Finset (Entry n) → Prop) :
    MeasurableSet (a.accepted Ω p S guard) := by
  unfold accepted
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (a.ok_measurable Ω p S guard)

def conditional (guard : Finset (Entry n) → Prop) (Ω : Finset (Entry n)) :=
  (sequenceLaw n r).real (a.accepted Ω p S guard)

/-- At most 8r draw failures are charged for each acceptable mask,
regardless of the number of steps taken or the spectrum of the target. -/
theorem probability_bounds {A : Type*}
    (hn : 2 ≤ n) (hr : r ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (hs : s.card ≤ 3) (bad : A → Finset (Entry n) → Prop)
    (hmask : ∀ i ∈ s, probability p (bad i) ≤ 1 / (n:ℝ)^20) :
    let guard := fun Ω => ∀ i ∈ s, ¬bad i Ω
    1 - 1 / (n : ℝ)^10 ≤ bernoulli p (a.conditional p S guard) ∧
    ∀ m : ℕ, m ≤ n^2 → p * (n : ℝ)^2 = m →
      1 - 1 / (n : ℝ)^10 ≤ fixed m (a.conditional p S guard) := by
  let guard := fun Ω => ∀ i ∈ s, ¬bad i Ω
  refine adaptive_success hn hr (by simp [Entry, sq]) hp hp' s hs bad hmask
    (fun Ω => a.ok Ω p S guard) (fun Ω => a.ok_measurable Ω p S guard)
    (fun Ω => stages Ω p S) ?_
  intro Ω hΩ
  exact ⟨Windows.occupied_card _ _,
    fun _ ht _ _ => ⟨hΩ,fun hh => False.elim (ht hh)⟩,
    fun t _ => a.risk Ω p S hΩ t⟩

end Algorithm
end Fast.Gaussian
