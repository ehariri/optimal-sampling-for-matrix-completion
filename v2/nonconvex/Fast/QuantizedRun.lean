import Fast.QuantizedProgram

/-!
# Quantized adaptive recovery

An arbitrary predicate of a rounded prefix is measurable on Gaussian
seed space. The same argument applies to every finite output, regardless
of the choices made while constructing bases or diagonalizing a small
matrix. Conditional on the past, each occupied stage needs one projected
test. The result is independent of the number of unoccupied stages.
-/

open Fast.Recovery Fast.Numerics Fast.MaskAverage Fast.Isometry Fast.Gaussian MeasureTheory
noncomputable section
namespace Fast.Quantized

variable {n r : ℕ} {H : Type*}

abbrev Codes (n r t : ℕ) := Fin t → Fin r → Fin n → ℤ

def prefixCode (t : ℕ) (y : Seed n r) : Codes n r t :=
  fun k j i => encode n (y k j i)

def restore {t : ℕ} (a : Codes n r t) : Seed n r :=
  fun k j i => if h : k < t then decode n (a ⟨k,h⟩ j i) else 0

theorem measurable_prefixCode (t : ℕ) : Measurable (prefixCode (n := n) (r := r) t) := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i => (encode_measurable n).comp ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp (measurable_pi_apply k.val))

/-- The prefix is encoded by a finite array of integers. The arbitrary
function of those codes is measurable because the code space is countable. -/
theorem measurable_prefix {Z : Type*} [MeasurableSpace Z] (f : Seed n r → Z) (t : ℕ)
    (h : ∀ y z, (∀ i < t, y i = z i) → f y = f z) :
    Measurable (fun y => f (stream y)) := by
  have he : (fun y => f (stream y)) = (f ∘ restore) ∘ prefixCode t := by
    funext y
    refine h _ _ fun i hi => ?_
    ext j k
    simp [restore,stream,rounded,prefixCode,hi]
  rw [he]
  exact (measurable_of_countable _).comp (measurable_prefixCode t)

theorem measurable_output (a : Program n r H) (Ω : Finset (Entry n)) (B : Mat n) (k : ℕ) :
    Measurable (fun y => a.output Ω B (stream y) k) :=
  measurable_prefix (fun z => a.output Ω B z k) k
    (fun _ _ h => congrArg a.estimate (a.state_past Ω B h))

/-- The hypothesis AtRisk is on the inputs actually fed to the
algorithm. The first-failure probability is on the original Gaussian
space, whose fresh coordinate is rounded before it reaches the algorithm. -/
theorem adaptive_tail (hn : 2 ≤ n) (hr : r ≤ n) (ok : ℕ → Seed n r → Prop) (t : ℕ)
    (hm : MeasurableSet (firstFailure (fun k y => ok k (stream y)) t))
    (hstep : AtRisk ok t) :
    (sequenceLaw n r).real (firstFailure (fun k y => ok k (stream y)) t) ≤ 1/(n:ℝ)^20 := by
  rw [← (refresh_law t).measureReal_preimage hm.nullMeasurableSet]
  apply fiber_bound (hm.preimage (measurable_refresh _)) (by positivity)
  intro y
  let B := {g : Draw n r | stream (refresh t (g,y)) ∈ firstFailure ok t}
  change (law n r).real B ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨g,hg⟩ := h
    obtain ⟨V,hV,hs⟩ := hstep (stream (refresh t (g,y))) hg.1
    refine (measureReal_mono ?_).trans (rounded_failure hn hr V hV)
    intro z hz hgood
    exact hz.2 (hs (stream (refresh t (z,y)))
      (fun i hi => by simp [stream,refresh,hi.ne]) hz.1
      (by simpa [stream,refresh] using hgood))
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty]
    positivity

namespace Program

variable [NeZero n] (a : Program n r H) (Ω : Finset (Entry n)) (p : ℝ)
    {M : MatrixCompletion.Mat n n} (S : MatrixCompletion.CompactSVD M r)

def ok (guard : Finset (Entry n) → Prop) (k : ℕ) (z : Seed n r) : Prop :=
  guard Ω ∧ (k ∈ Algorithm.stages Ω p S →
    Pass (a.input Ω (observe Ω (vector M)) p k z) (z k))

theorem ok_measurable (guard : Finset (Entry n) → Prop) (k : ℕ) :
    MeasurableSet {y | a.ok Ω p S guard k (stream y)} := by
  apply measurableSet_setOf.mpr
  apply measurable_prefix (a.ok Ω p S guard k) (k+1)
  intro y z hp
  unfold ok
  rw [a.input_past Ω _ p (fun i (hi : i < k) => hp i (Nat.lt_succ_of_lt hi)),
    hp k (Nat.lt_succ_self _)]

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

end Program
namespace Program
variable [NeZero n] (a : Program n r H) {M : MatrixCompletion.Mat n n}
    {p μ : ℝ} {S : MatrixCompletion.CompactSVD M r}

/-- Recovery for arbitrary deterministic implementations on a finite
grid. The remaining step is deterministic and quantifies over all draws
that pass the occupied-stage tests, including every accepted grid path. -/
theorem recovery {A : Type*}
    (hn : 2 ≤ n) (hr : r ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (hs : s.card ≤ 3) (bad : A → Finset (Entry n) → Prop)
    (hmask : ∀ i ∈ s, probability p (bad i) ≤ 1 / (n:ℝ)^20)
    (h : ∀ Ω, (∀ i ∈ s, ¬bad i Ω) → ∀ z : Seed n r,
      (∀ k ∈ Windows.occupied S.σ (initial p (observe Ω (vector M))),
        Pass (a.input Ω (observe Ω (vector M)) p k z) (z k)) →
      Recovers (vector M) μ r (a.output Ω (observe Ω (vector M)) z)) :
    ∃ E : Finset (Entry n) → Set (Seed n r),
      (∀ Ω, MeasurableSet (E Ω)) ∧
      (1 - 1 / (n : ℝ)^10 ≤ bernoulli p (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
      (∀ m : ℕ, m ≤ n^2 → p * (n : ℝ)^2 = m →
        1 - 1 / (n : ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
      ∀ Ω, ∀ y ∈ E Ω, Recovers (vector M) μ r
        (a.output Ω (observe Ω (vector M)) (stream y)) := by
  let guard := fun Ω => ∀ i ∈ s, ¬bad i Ω
  let accept := fun Ω k (y : Seed n r) => a.ok Ω p S guard k (stream y)
  have hm (Ω : Finset (Entry n)) : MeasurableSet {y | ∀ k, accept Ω k y} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (a.ok_measurable Ω p S guard)
  have he := square_run_success hn hr (by simp [Entry, sq]) hp hp' s hs bad hmask
    (sequenceLaw n r) accept hm (fun Ω => Algorithm.stages Ω p S)
  have hg := he (by
    intro Ω hΩ
    refine ⟨Windows.occupied_card _ _, fun _ ht _ _ => ⟨hΩ,
      fun hh => False.elim (ht hh)⟩, fun k _ => ?_⟩
    exact adaptive_tail hn hr (a.ok Ω p S guard) k
      (firstFailure_measurable (a.ok_measurable Ω p S guard)) (a.risk Ω p S hΩ k))
  exact ⟨fun Ω => {y | ∀ k, accept Ω k y}, hm, hg.1, hg.2,
    fun Ω y hy => h Ω (hy 0).1 (stream y) (fun k => (hy k).2)⟩

end Program
end Fast.Quantized
