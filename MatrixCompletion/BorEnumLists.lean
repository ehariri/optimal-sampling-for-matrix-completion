import MatrixCompletion.BorEnum
import MatrixCompletion.BorSpanLists

/-! # From σ-compact relations to measurable tangent lists -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Minimax Leverage Module SampleReuse
attribute [local instance] rectMatSpace rectMatSingleton
  UniqueObservation.matBorel UniqueObservation.matLC UniqueObservation.matSC
variable {n m r D N : ℕ} {C : ℝ}

/-- Enumerate the candidate matrices as Borel functions of the observations. -/
theorem bor_enumerate (S : Set (Mat n m × Mat n m)) (hs : IsSigmaCompact S)
    (cap : ∀ Y : Mat n m, ∀ F : Finset (Mat n m), (∀ X ∈ F, (Y,X) ∈ S) → F.card ≤ N) :
    ∃ L : Fin N → Mat n m → Mat n m, (∀ i, Measurable (L i)) ∧
      ∀ Y X : Mat n m, (Y,X) ∈ S → ∃ i, L i Y = X :=
  FiberEnumeration.enumerate S hs cap

/-- A geometric list certificate expressed solely by the relation between
observations and regular candidates. No ordering of its fibers is supplied. -/
def BorSigmaLists (n m r D : ℕ) (C : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Real.exp (C * (r * (n:ℝ))) ∧
      ∃ P : Sample n m → Set (Mat n m × Mat n m), (∀ Ω, IsSigmaCompact (P Ω)) ∧
        (∀ Ω Y, ∀ F : Finset (Mat n m), (∀ X ∈ F, (Y,X) ∈ P Ω) → F.card ≤ N) ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          ∃ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S ∧ finrank ℝ W ≤ D ∧
            ∀ Ω : Sample n m, Set.InjOn (sampleProj Ω) (W : Set (Mat n m)) →
              (sampleProj Ω X,X) ∈ P Ω

/-- Enumerate before observing the data, separately at each profile and mask. -/
theorem BorSigmaLists.tangentLists (h : BorSigmaLists n m r D C) :
    BorTangentLists n m r D C := by
  intro z hz
  obtain ⟨N,pos,size,P,sig,cap,cover⟩ := h z hz
  choose L meas all using fun Ω => bor_enumerate (P Ω) (sig Ω) (cap Ω)
  refine ⟨N,pos,size,L,meas,fun X S hs => ?_⟩
  obtain ⟨W,sub,dim,hit⟩ := cover X S hs
  exact ⟨W,sub,dim,fun Ω inj => all Ω _ X (hit Ω inj)⟩

end
end MatrixCompletion.Nonadaptive
