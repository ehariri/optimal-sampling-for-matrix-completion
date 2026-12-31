import Fast.Gaussian
import Fast.NumericsStarts
import Mathlib.Probability.ProductMeasure

/-!
# Gaussian power starts on a single mask

The seed contains the entire independent sequence of standard Gaussian
blocks. Replacing one coordinate by a fresh draw preserves this law. To
bound first failure at an occupied step, fix all the other coordinates
and choose the leading right frame for a successful prefix. This argument
does not need a measurable selection of the singular vectors.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.MaskAverage MeasureTheory
noncomputable section
namespace Fast.Gaussian

variable {n r : ℕ}

abbrev Seed (n r : ℕ) := ℕ → Draw n r
abbrev sequenceLaw (n r : ℕ) := Measure.infinitePi fun _ : ℕ => law n r

def refresh (t : ℕ) (p : Draw n r × Seed n r) : Seed n r :=
  fun i => if i = t then p.1 else p.2 i

theorem measurable_refresh (t : ℕ) : Measurable (refresh (n := n) (r := r) t) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i = t
  · simp only [refresh, hi, if_true]
    exact measurable_fst
  · simp only [refresh, hi, if_false]
    exact (measurable_pi_apply i).comp measurable_snd

theorem refresh_law (t : ℕ) :
    MeasurePreserving (refresh t) ((law n r).prod (sequenceLaw n r)) (sequenceLaw n r) := by
  refine ⟨measurable_refresh t, ?_⟩
  apply Measure.eq_infinitePi
  intro s E hE
  rw [Measure.map_apply (measurable_refresh _) (MeasurableSet.pi s.countable_toSet hE)]
  by_cases ht : t ∈ s
  · have he : refresh t ⁻¹' Set.pi (s : Set ℕ) E =
        E t ×ˢ Set.pi (↑(s.erase t) : Set ℕ) E := by
      ext p
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [refresh] using h t ht
        · intro i hi
          have hi' := Finset.mem_erase.mp hi
          simpa [refresh, hi'.1] using h i hi'.2
      · rintro ⟨hx,hy⟩ i hi
        by_cases hi' : i = t
        · subst i; simpa [refresh] using hx
        · simpa [refresh, hi'] using hy i (Finset.mem_erase.mpr ⟨hi',hi⟩)
    rw [he, Measure.prod_prod, Measure.infinitePi_pi, Finset.mul_prod_erase s (fun i => law n r (E i)) ht]
    exact fun i hi => hE i (Finset.mem_erase.mp hi).2
  · have he : refresh t ⁻¹' Set.pi (s : Set ℕ) E =
        Set.univ ×ˢ Set.pi (s : Set ℕ) E := by
      ext p
      constructor
      · intro h
        refine ⟨Set.mem_univ _, ?_⟩
        intro i hi
        have hi' : i ≠ t := fun hi' => ht (hi' ▸ hi)
        simpa [refresh, hi'] using h i hi
      · rintro ⟨_,hy⟩ i hi
        have hi' : i ≠ t := fun hi' => ht (hi' ▸ hi)
        simpa [refresh, hi'] using hy i hi
    rw [he, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ hE]

/-- Any good prefix determines an orthonormal frame that works for
every continuation of that prefix. Only good continuations matter. -/
def AtRisk (ok : ℕ → Seed n r → Prop) (t : ℕ) : Prop :=
  ∀ y, (∀ i < t, ok i y) → ∃ V : Block n r, Ortho V ∧
    ∀ z, (∀ i < t, y i = z i) → (∀ i < t, ok i z) → Good V (z t) → ok t z

theorem firstFailure_measurable {ok : ℕ → Seed n r → Prop} {t : ℕ}
    (hm : ∀ i, MeasurableSet {y | ok i y}) : MeasurableSet (firstFailure ok t) := by
  unfold firstFailure
  rw [Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) (hm t).compl
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => hm i

theorem adaptive_tail (hn : 2 ≤ n) (hr : r ≤ n) (ok : ℕ → Seed n r → Prop) (t : ℕ)
    (hm : MeasurableSet (firstFailure ok t)) (hstep : AtRisk ok t) :
    (sequenceLaw n r).real (firstFailure ok t) ≤ 1 / (n:ℝ)^20 := by
  rw [← (refresh_law t).measureReal_preimage hm.nullMeasurableSet]
  apply fiber_bound (hm.preimage (measurable_refresh _)) (by positivity)
  intro y
  let B := {g : Draw n r | refresh t (g,y) ∈ firstFailure ok t}
  change (law n r).real B ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨g,hg⟩ := h
    obtain ⟨V,hV,hs⟩ := hstep (refresh t (g,y)) hg.1
    refine (measureReal_mono ?_).trans (failure hn hr V hV)
    intro z hz hgood
    exact hz.2 (hs (refresh t (z,y))
      (fun i hi => by simp [refresh, hi.ne]) hz.1 (by simpa [refresh] using hgood))
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty]
    positivity

/-- The true joint probability bound for a single mask and all adaptive
occupied steps. The mask hypotheses are the three failure masses, and
the numerical hypotheses are deterministic implications on good prefixes. -/
theorem adaptive_success {I A : Type*} [Fintype I] {p : ℝ}
    (hn : 2 ≤ n) (hr : r ≤ n) (hsize : Fintype.card I = n ^ 2)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (hs : s.card ≤ 3) (bad : A → Finset I → Prop)
    (hmask : ∀ a ∈ s, probability p (bad a) ≤ 1 / (n : ℝ)^20)
    (ok : Finset I → ℕ → Seed n r → Prop)
    (hm : ∀ Ω i, MeasurableSet {y | ok Ω i y})
    (steps : Finset I → Finset ℕ)
    (hnum : ∀ Ω, (∀ a ∈ s, ¬bad a Ω) →
      (steps Ω).card ≤ 8 * r ∧
      (∀ t ∉ steps Ω, ∀ y, (∀ i < t, ok Ω i y) → ok Ω t y) ∧
      ∀ t ∈ steps Ω, AtRisk (ok Ω) t) :
    1 - 1 / (n : ℝ)^10 ≤ bernoulli p (runSuccess (sequenceLaw n r) ok) ∧
    ∀ m : ℕ, m ≤ n^2 → p * (n : ℝ)^2 = m →
      1 - 1 / (n : ℝ)^10 ≤ fixed m (runSuccess (sequenceLaw n r) ok) := by
  apply square_run_success hn hr hsize hp hp' s hs bad hmask (sequenceLaw n r) ok _ steps
  · intro Ω hΩ
    obtain ⟨hcard, hsafe, hstep⟩ := hnum Ω hΩ
    exact ⟨hcard, hsafe, fun t ht =>
      adaptive_tail hn hr _ _ (firstFailure_measurable (hm Ω)) (hstep t ht)⟩
  · intro Ω
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (hm Ω)

section PowerStart

variable {q c : ℕ} {Y P : Sq n}

/-- The right inverse on the good event suffices even when the
actual power sketch includes additional, recycled columns. -/
theorem Good.start (hn : 2 ≤ n) (hc : n ≤ 2^c) (u : Plus Y q)
    (b : Band Y r) (hb : ‖b.rest‖ ≤ 1/100)
    {D : Block r q} (hd : u.V = b.V.comp D) (hd' : ‖D‖ ≤ 1)
    {g : Draw n r} (hg : Good b.V g)
    (hspan : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp (block g)) = 0) :
    Nonempty (u.Start P (1 / (n:ℝ)^60)) := by
  obtain ⟨J,hJ,hi⟩ := hg.inverse hn
  exact u.random_start (by omega) hc b hb hd hd' hg.1 hJ hi hspan

/-- Uniformly over how the projection is chosen after seeing the draw,
the occupied-step power certificate fails with probability at most n⁻²⁰. -/
theorem power_start_tail (hn : 2 ≤ n) (hr : r ≤ n) (hc : n ≤ 2^c) (u : Plus Y q)
    (b : Band Y r) (hb : ‖b.rest‖ ≤ 1/100)
    {D : Block r q} (hd : u.V = b.V.comp D) (hd' : ‖D‖ ≤ 1) :
    (law n r).real {g | ∃ P : Sq n,
      (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp (block g)) = 0 ∧
      ¬Nonempty (u.Start P (1 / (n:ℝ)^60))} ≤ 1 / (n:ℝ)^20 := by
  refine (measureReal_mono ?_).trans (failure hn hr b.V b.right)
  rintro g ⟨P,hspan,hfail⟩ hg
  exact hfail (hg.start hn hc u b hb hd hd' hspan)

end PowerStart

end Fast.Gaussian
