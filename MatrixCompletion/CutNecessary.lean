import MatrixCompletion.DeltaRisk

/-! # Necessary observation inequalities for a common score profile

For each record, a decoder can assign total success probability at most
one to targets with the same observed entries. Summing over all targets
then averaging over records yields the inequality for the mask law.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

open private marginal_sum from MatrixCompletion.DeltaRisk in
/-- Every finite set of compatible targets must satisfy the cut inequality,
including when the decoder sees a refinement of the observed mask. -/
theorem Solves.cut {n m r : ℕ} {z : Scores n m} {δ : ℝ} {w : Weight n m}
    (ok : Solves r δ z w) (G : Finset (Mat n m))
    (good : ∀ X ∈ G, ∃ S : CompactSVD X r, scores S = z) :
    (1-δ) * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  let Y (Ω : Sample n m) := G.image (sampleProj Ω)
  let hit (t : β) (X : Mat n m) :=
    (A t (sampleProj (f t) X) : Measure (Mat n m)).real {X}
  have input (X) (hX : X ∈ G) : 1-δ ≤ ∑ t, p t * hit t X := by
    obtain ⟨S,hS⟩ := good X hX
    have h : (∑ t, p t * (1-hit t X)) ≤ δ := hA _ S hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have count (t : β) : ∑ X ∈ G, hit t X ≤ ((Y (f t)).card : ℝ) := by
    let Q (y : Mat n m) : Measure (Mat n m) := A t y
    have one (y : Mat n m) : (∑ X ∈ G, (Q y).real {X}) ≤ 1 := by
      haveI : IsProbabilityMeasure (Q y) := (A t y).prop
      have dis : (↑G : Set (Mat n m)).PairwiseDisjoint
          (fun X => ({X} : Set (Mat n m))) := by
        intro X _ X' _ h
        exact Set.disjoint_singleton.mpr h
      rw [← measureReal_biUnion_finset (μ := Q y) dis (fun _ _ => measurableSet_singleton _)]
      exact measureReal_le_one
    calc
      _ ≤ ∑ X ∈ G, ∑ y ∈ Y (f t), (Q y).real {X} := by
        refine sum_le_sum fun X hX => ?_
        exact single_le_sum (f := fun y => (Q y).real {X}) (fun _ _ => measureReal_nonneg)
          (mem_image_of_mem (sampleProj (f t)) hX)
      _ = ∑ y ∈ Y (f t), ∑ X ∈ G, (Q y).real {X} := sum_comm
      _ ≤ ∑ _ ∈ Y (f t), (1 : ℝ) := sum_le_sum fun y _ => one y
      _ = _ := by simp
  calc
    _ = ∑ _ ∈ G, (1-δ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ X ∈ G, ∑ t, p t * hit t X := sum_le_sum input
    _ = ∑ t, p t * ∑ X ∈ G, hit t X := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * ((Y (f t)).card : ℝ) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (count t) (hp t)
    _ = _ := marginal_sum f p law (fun Ω => ((Y Ω).card : ℝ))

end
end MatrixCompletion.Nonadaptive
