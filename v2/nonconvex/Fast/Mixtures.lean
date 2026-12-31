import Fast.RawTests
import Mathlib.Analysis.Convex.Topology

/-!
# Passing the mask estimates through closed convex mixtures

A point of the hull is a whole random function of the observation set.
The integrals in the filter have deterministic parameters. Taking a
different mixture at each observation set would invalidate this argument.
-/
noncomputable section
namespace Fast.Mixtures
open Coefficients Finset
open scoped Classical

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p α C B θ : ℝ} {n k t : ℕ} {s : Shape} {I : Type*} [Fintype I]

theorem via_hull {S : Set X} {x : X} (hx : x ∈ closedConvexHull ℝ S)
    (v : X → Finset I → ℝ) (hv : Continuous v)
    (mix : ∀ u w : X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∀ Ω, |v (a • u + b • w) Ω| ≤ a * v u Ω + b * v w Ω)
    (base : ∀ y ∈ S, Term p α C B θ n k t s (v y)) :
    Term p α C B θ n k t s (v x) := by
  let A := {y | Term p α C B θ n k t s (v y)}
  have hc : Convex ℝ A := by
    intro u hu w hw a b ha hb hab
    apply Term.dominated (Term.blend ha hb hab hu hw)
    intro Ω
    exact (mix u w a b ha hb hab Ω).trans (le_abs_self _)
  have hcl : IsClosed A := by
    refine IsSeqClosed.isClosed ?_
    intro f z hf hz
    exact Term.limit (f := v ∘ f) hf ((hv.tendsto z).comp hz)
  exact closedConvexHull_min (fun _ h => base _ h) hc hcl hx

theorem linear {S : Set X} {T : Set Y} {x : X}
    (F : X →L[ℝ] Y) (hx : x ∈ closedConvexHull ℝ S)
    (hF : ∀ y ∈ S, F y ∈ closedConvexHull ℝ T) :
    F x ∈ closedConvexHull ℝ T :=
  closedConvexHull_min (t := F ⁻¹' closedConvexHull ℝ T) (fun _ h => hF _ h)
    (convex_closedConvexHull.linear_preimage F.toLinearMap)
    (isClosed_closedConvexHull.preimage F.continuous) hx

theorem separate {J : Type*} [Fintype J] [DecidableEq J]
    {S : J → Set X} {T : Set Y} {x : J → X}
    (F : (J → X) → Y)
    (coord : ∀ z i, ∃ L : X →L[ℝ] Y, ∀ w, F (Function.update z i w) = L w)
    (hx : ∀ i, x i ∈ closedConvexHull ℝ (S i))
    (hF : ∀ z, (∀ i, z i ∈ S i) → F z ∈ closedConvexHull ℝ T) :
    F x ∈ closedConvexHull ℝ T := by
  suffices ∀ u : Finset J, ∀ z, (∀ i ∈ u, z i ∈ closedConvexHull ℝ (S i)) →
      (∀ i ∉ u, z i ∈ S i) → F z ∈ closedConvexHull ℝ T from
    this univ x (fun i _ => hx i) (by simp)
  intro u
  induction u using Finset.induction_on with
  | empty => exact fun z _ h => hF z (fun i => h i (notMem_empty _))
  | @insert i u hi ih =>
    intro z hz hz'
    obtain ⟨L,hL⟩ := coord z i
    have ha : F z = L (z i) := by simpa using hL (z i)
    rw [ha]
    apply linear L (hz i (mem_insert_self ..))
    intro w hw
    rw [← hL]
    apply ih
    · intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji]
      exact hz j (mem_insert_of_mem hj)
    · intro j hj
      by_cases e : j = i
      · subst j; simpa using hw
      · rw [Function.update_of_ne e]
        exact hz' j (by simp [e,hj])

end Fast.Mixtures
