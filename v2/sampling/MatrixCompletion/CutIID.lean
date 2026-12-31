import MatrixCompletion.CutCompact
import MatrixCompletion.DeltaOneIidLower

/-! # Exact finite tests for independent sampling with replacement

A test uses the full probability of each ordered tuple, including repeated
entries. A decoder that sees only the distinct entries attains the same
guarantee as any decoder that also sees order and multiplicities.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

variable {n m r k : ℕ} {δ : ℝ}

private theorem iid_cut_mask (p : Law n m) (k : ℕ) :
    ∃ w : Weight n m, IsLaw w ∧ ∀ g : Sample n m → ℝ,
      (∑ Ω, w Ω * g Ω) = ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * g (univ.image x) := by
  let mass (x : Fin k → Entry n m) := ∏ t, p.prob (x t)
  let w (Ω : Sample n m) := ∑ x, if univ.image x = Ω then mass x else 0
  have avg (g : Sample n m → ℝ) :
      (∑ Ω, w Ω * g Ω) = ∑ x, mass x * g (univ.image x) := by
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  refine ⟨w,⟨fun Ω => sum_nonneg fun x _ =>
    ite_nonneg (prod_nonneg fun _ _ => p.nonneg _) le_rfl,?_⟩,avg⟩
  have total : ∑ x, mass x = 1 := iid_total k _ p.mass
  simpa only [mul_one,total] using avg (fun _ => 1)

/-- A given sampling plan works precisely when every finite test in every
score profile satisfies the ordered-record inequality. -/
theorem iid_plan_iff_cuts (P : Plan n m) (hu : δ ≤ 1) :
    (∃ A : Decoder n m k, ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ) ↔
      ∀ z : Scores n m, ∀ G : Finset (Mat n m), InProfile r z G →
        (1-δ)*G.card ≤ ∑ x : Fin k → Entry n m,
          (∏ t, (P z).prob (x t)) * (G.image (sampleProj (univ.image x))).card := by
  constructor
  · rintro ⟨A,hA⟩ z G good
    obtain ⟨w,_,ok,avg⟩ := iid_record_solves P A hA z
    exact (ok.cut G good).trans (avg fun Ω => ((G.image (sampleProj Ω)).card : ℝ)).le
  · intro pass
    choose w hw avg using fun z => iid_cut_mask (P z) k
    have cuts (z : Scores n m) (G : Finset (Mat n m)) (good : InProfile r z G) :
        ObservationCut (w z) (1-δ) G :=
      (pass z G good).trans (avg z fun Ω => ((G.image (sampleProj Ω)).card : ℝ)).ge
    choose A hA using fun z => cut_mask_solves (hw z) hu (cuts z)
    refine ⟨fun z x => A z (univ.image x),fun X S => ?_⟩
    let loss (Ω : Sample n m) :=
      1 - (A (scores S) Ω (sampleProj Ω X) : Measure (Mat n m)).real {X}
    exact (avg (scores S) loss).ge.trans (hA (scores S) X S rfl)

/-- A count is feasible if and only if one plan passes all finite tests. -/
theorem iid_iff_cuts (hu : δ ≤ 1) :
    (k:ℝ) ∈ iidBudgets n m r δ ↔
      ∃ P : Plan n m, ∀ z : Scores n m, ∀ G : Finset (Mat n m), InProfile r z G →
        (1-δ)*G.card ≤ ∑ x : Fin k → Entry n m,
          (∏ t, (P z).prob (x t)) * (G.image (sampleProj (univ.image x))).card := by
  constructor
  · rintro ⟨j,eq,P,A,good⟩
    obtain rfl := Nat.cast_injective (R:=ℝ) eq
    exact ⟨P,(iid_plan_iff_cuts P hu).mp ⟨A,good⟩⟩
  · rintro ⟨P,pass⟩
    exact ⟨k,rfl,P,(iid_plan_iff_cuts P hu).mpr pass⟩

end
end MatrixCompletion.Nonadaptive
