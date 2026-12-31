import MatrixCompletion.BorSpan
import MatrixCompletion.BorListFixed

/-! # Passing from a tangent list certificate to a sampling plan -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage Module SampleReuse
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r D : ℕ} {C : ℝ}

theorem observes_iff_injOn (W : Submodule ℝ (Mat n m)) (Ω : Sample n m) :
    Observes W Ω ↔ Set.InjOn (sampleProj Ω) (W : Set (Mat n m)) := by
  constructor
  · intro ok X hx Y hy eq
    apply sub_eq_zero.mp (ok (X-Y) (W.sub_mem hx hy) ?_)
    intro e he
    simpa only [sampleProj, if_pos he, Matrix.sub_apply, sub_eq_zero] using
      congrFun (congrFun eq e.1) e.2
  · intro inj X hx van
    refine inj hx W.zero_mem ?_
    ext i j
    by_cases h : (i,j) ∈ Ω
    · simp only [sampleProj, if_pos h, van (i,j) h, Matrix.zero_apply]
    · simp only [sampleProj, if_neg h]

/-- The deterministic premise on a chart construction. The subspace may
depend on the target, but the list of measurable functions may not. -/
def BorTangentLists (n m r D : ℕ) (C : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Real.exp (C * (r * (n:ℝ))) ∧
      ∃ L : Sample n m → Fin N → Mat n m → Mat n m, (∀ Ω i, Measurable (L Ω i)) ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          ∃ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S ∧ finrank ℝ W ≤ D ∧
            ∀ Ω : Sample n m, Set.InjOn (sampleProj Ω) (W : Set (Mat n m)) →
              ∃ i, L Ω i (sampleProj Ω X) = X

/-- Sampling needs no information about the chart or its tangent subspace. -/
theorem BorTangentLists.lists (h : BorTangentLists n m r D C)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (room : (D:ℝ) ≤ 2*(r*(n:ℝ))) :
    BorLists n m r D (r*(n:ℝ)) C := by
  intro z hz
  obtain ⟨N,hN,cap,L,meas,cover⟩ := h z hz
  obtain ⟨π,_,bound⟩ := tangent_sample hr hrm hmn hz room
  refine ⟨π,N,hN,cap,L,meas,fun X S hs => ?_⟩
  obtain ⟨W,sub,dim,ok⟩ := cover X S hs
  refine (bound X S hs W sub dim).trans (sum_le_sum fun x _ => ?_)
  by_cases full : Observes W (univ.image x)
  · rw [if_pos full, if_pos (ok _ ((observes_iff_injOn _ _).mp full))]
  rw [if_neg full]
  split
  · exact prod_nonneg fun _ _ => π.nonneg _
  · exact le_rfl

end
end MatrixCompletion.Nonadaptive
