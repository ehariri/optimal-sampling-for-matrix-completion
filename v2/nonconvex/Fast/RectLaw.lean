import Fast.RectLawMask
import Fast.RectLawSeed

/-!
# Transfer of events under restriction of both sources of randomness

For each physical mask take a measurable union over all possible
padded masks. Only one successful padded realization is required. The
physical seed itself has the product Gaussian law independently of the
mask. A further physical mask exception can be imposed after projection.
-/

noncomputable section
namespace Fast.RectLaw
open Finset Fast.MaskAverage Fast.Gaussian MeasureTheory
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J] {n₂ N r : ℕ}
  {p α β γ : ℝ}

omit [Fintype I] in
/-- A lossless measurable family with square witnesses. -/
theorem project (e : I ↪ J) (f : Fin n₂ ↪ Fin N)
    {E : Finset J → Set (Seed N r)} (hm : ∀ Θ, MeasurableSet (E Θ))
    (extra : Finset J → Prop) (safe : Finset I → Prop) :
    ∃ F : Finset I → Set (Seed n₂ r),
      (∀ Ω, MeasurableSet (F Ω)) ∧
      (∀ Θ, extra Θ → safe (mask e Θ) →
        (sequenceLaw N r).real (E Θ) ≤ (sequenceLaw n₂ r).real (F (mask e Θ))) ∧
      ∀ Ω y, y ∈ F Ω → safe Ω ∧
        ∃ Θ z, z ∈ E Θ ∧ extra Θ ∧ mask e Θ = Ω ∧ seed f z = y := by
  choose A hA hs hμ using fun Θ => project_good f (hm Θ)
  let F (Ω : Finset I) := {y | safe Ω ∧ ∃ Θ, extra Θ ∧ mask e Θ = Ω ∧ y ∈ A Θ}
  refine ⟨F, ?_, ?_, ?_⟩
  · intro Ω
    by_cases h : safe Ω
    · simp only [F, h, true_and, Set.setOf_exists]
      refine MeasurableSet.iUnion fun Θ => ?_
      by_cases h₁ : extra Θ <;> by_cases h₂ : mask e Θ = Ω <;> simp [h₁,h₂,hA]
    · simp [F,h]
  · intro Θ hθ hΩ
    exact (hμ Θ).trans (measureReal_mono fun _ hy => ⟨hΩ,Θ,hθ,rfl,hy⟩)
  · rintro Ω y ⟨hΩ,Θ,hθ,he,hy⟩
    obtain ⟨z,hz,rfl⟩ := hs Θ hy
    exact ⟨hΩ,Θ,z,hz,hθ,he,rfl⟩

/-- The Bernoulli failure estimate absorbs both a further square
exception and a physical mask exception without requiring independence. -/
theorem restrict_failure (e : I ↪ J) (f : Fin n₂ ↪ Fin N)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    {E : Finset J → Set (Seed N r)} (hm : ∀ Θ, MeasurableSet (E Θ))
    (hE : MaskAverage.bernoulli p (fun Θ => (sequenceLaw N r).real (E Θ)ᶜ) ≤ α)
    (extra : Finset J → Prop) (he : probability p (fun Θ => ¬extra Θ) ≤ β)
    (safe : Finset I → Prop) (hs : probability p (fun Ω => ¬safe Ω) ≤ γ) :
    ∃ F : Finset I → Set (Seed n₂ r),
      (∀ Ω, MeasurableSet (F Ω)) ∧
      (MaskAverage.bernoulli p (fun Ω => (sequenceLaw n₂ r).real (F Ω)ᶜ) ≤ α+β+γ) ∧
      ∀ Ω y, y ∈ F Ω → safe Ω ∧
        ∃ Θ z, z ∈ E Θ ∧ extra Θ ∧ mask e Θ = Ω ∧ seed f z = y := by
  obtain ⟨F,hF,hL,hW⟩ := project e f hm extra safe
  refine ⟨F,hF,?_,hW⟩
  let b (Θ : Finset J) : ℝ := if ¬extra Θ then 1 else 0
  let c (Ω : Finset I) : ℝ := if ¬safe Ω then 1 else 0
  have hpoint (Θ : Finset J) :
      (sequenceLaw n₂ r).real (F (mask e Θ))ᶜ ≤
        (sequenceLaw N r).real (E Θ)ᶜ + b Θ + c (mask e Θ) := by
    by_cases ht : extra Θ
    · by_cases hΩ : safe (mask e Θ)
      · simp only [measureReal_compl (hF _), measureReal_compl (hm _),
          measureReal_univ_eq_one, b, c, ht, hΩ, not_true_eq_false, if_false, add_zero]
        exact sub_le_sub_left (hL Θ ht hΩ) _
      · simp only [b,c,ht,hΩ,not_true_eq_false,not_false_eq_true,if_false,if_true,add_zero]
        exact measureReal_le_one.trans (le_add_of_nonneg_left measureReal_nonneg)
    · have hc : 0 ≤ c (mask e Θ) := by unfold c; split <;> norm_num
      rw [show b Θ = 1 by simp [b,ht]]
      exact measureReal_le_one.trans
        ((le_add_of_nonneg_left measureReal_nonneg).trans (le_add_of_nonneg_right hc))
  rw [← mask_law p e]
  refine (bernoulli_mono hp hp' hpoint).trans ?_
  rw [bernoulli_add, bernoulli_add, mask_law p e c]
  have hb : MaskAverage.bernoulli p b = probability p (fun Θ => ¬extra Θ) := by
    unfold probability
    congr 1
    funext Θ
    by_cases h : extra Θ <;> simp [b,h]
  have hc : MaskAverage.bernoulli p c = probability p (fun Ω => ¬safe Ω) := by
    unfold probability
    congr 1
    funext Ω
    by_cases h : safe Ω <;> simp [c,h]
  exact add_le_add (add_le_add hE (hb.le.trans he)) (hc.le.trans hs)

end Fast.RectLaw
