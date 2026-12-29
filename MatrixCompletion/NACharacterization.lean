import MatrixCompletion.NABernoulli

/-! # Joint omission probabilities characterize independent inclusion -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical

variable {n m : ℕ}

private theorem subset_mass (w : Weight n m) (s : Sample n m) :
    (∑ Ω ∈ s.powerset, w Ω) = chance w (fun Ω => Disjoint Ω sᶜ) := by
  unfold chance
  trans ∑ Ω ∈ univ.filter (fun Ω => Disjoint Ω sᶜ), w Ω
  · congr 1
    ext Ω
    simp [disjoint_compl_right_iff]
  · rw [sum_filter]
    refine sum_congr rfl fun Ω _ => ?_
    by_cases h : Disjoint Ω sᶜ <;> simp [h]

/-- Two mask weights agreeing on avoidance of each set agree on every
individual mask. This does not require assuming normalization. -/
theorem weight_ext_of_miss {w v : Weight n m}
    (h : ∀ B, chance w (fun Ω => Disjoint Ω B) = chance v (fun Ω => Disjoint Ω B)) :
    w = v := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    have all : (∑ Ω ∈ s.powerset, w Ω) = ∑ Ω ∈ s.powerset, v Ω := by
      rw [subset_mass, subset_mass, h]
    have proper : (∑ Ω ∈ s.powerset.erase s, w Ω) = ∑ Ω ∈ s.powerset.erase s, v Ω :=
      sum_congr rfl fun Ω hΩ => ih Ω (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp hΩ).2, (mem_erase.mp hΩ).1⟩)
    rw [sum_erase_eq_sub hs, sum_erase_eq_sub hs, all] at proper
    exact sub_right_injective proper

/-- Joint omission factors precisely for the ordinary product law of the
entry indicators, including probabilities equal to zero or one. -/
theorem independent_iff {w : Weight n m} :
    Independent w ↔ ∃ p : Entry n m → ℝ, (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ 1) ∧ w = bern p := by
  constructor
  · rintro ⟨q,lo,hi,miss⟩
    refine ⟨fun e => 1 - q e, fun e => sub_nonneg.mpr (hi e),
      fun e => sub_le_self _ (lo e), weight_ext_of_miss fun B => ?_⟩
    rw [miss, bern_miss]
    simp only [sub_sub_cancel]
  · rintro ⟨p,lo,hi,rfl⟩
    exact bern_independent p lo hi

end MatrixCompletion.Nonadaptive
