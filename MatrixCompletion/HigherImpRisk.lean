import MatrixCompletion.DeltaRisk
import MatrixCompletion.NAIncoherentGeometry
import MatrixCompletion.NAHiddenBase

/-! # Hidden sign families for every success level with an incoherence bound -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ} {μ δ : ℝ} {w : Weight n m}

open private avoid_atoms target_ne_zero changeScale marginal_sum from MatrixCompletion.DeltaRisk in
/-- With no score oracle the same record law is used for all permutations.
A common scale forces zero success on empty masks. -/
theorem HiddenSolves.payoff_bound (ok : HiddenSolves r μ δ w) (hr : 0 < r)
    (F : HiddenFamily n m r μ) :
    1-δ ≤ ∑ Ω, w Ω * payoff F.cells Ω := by
  letI := F.count
  letI := F.inhabited
  let g := payoff F.cells
  have hg : g ∅ = 0 := by simp [g,payoff]
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨c,hc,h0⟩ := avoid_atoms A F.matrix fun b => target_ne_zero hr (F.admissible b).choose
  let hit (t : β) (b : F.states) : ℝ :=
    (A t (sampleProj (f t) (c • F.matrix b)) : Measure (Mat n m)).real {c • F.matrix b}
  let N : ℝ := Fintype.card F.states
  have each (t : β) : (∑ b, hit t b) ≤ N * g (f t) := by
    by_cases he : f t = ∅
    · have obs (X : Mat n m) : sampleProj ∅ X = 0 := by
        ext i j
        simp [sampleProj]
      simp only [hit, obs, h0, he, hg, mul_zero, sum_const_zero, le_refl]
    rw [show g (f t) = survival F.cells (f t) from if_neg he]
    exact paired_success F.toPairedInputs _ (A t) hc
  have input (b : F.states) : 1 - δ ≤ ∑ t, p t * hit t b := by
    obtain ⟨S,hS,_⟩ := F.admissible b
    have h : (∑ t, p t * (1 - hit t b)) ≤ δ := hA _ (changeScale S hc) hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have hpN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hpN
  calc
    _ = ∑ _ : F.states, (1 - δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ b, ∑ t, p t * hit t b := sum_le_sum fun b _ => input b
    _ = ∑ t, p t * ∑ b, hit t b := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * (N * g (f t)) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hp t)
    _ = N * ∑ Ω, w Ω * g Ω := by
      rw [← marginal_sum f p law g, mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _

def narrowRect (F : IncoherentGeometry n m r μ) (σ : Equiv.Perm (Fin m))
    (i : Fin F.flat.k) : Sample n m :=
  F.flat.rows i ×ˢ (F.cols i).map σ.toEmbedding

open private shortPerm from MatrixCompletion.NAGeometry in
open private narrow_frame narrowPerm distinct_labels from MatrixCompletion.NAIncoherentGeometry in
/-- Realize the padded supports with the designated cells themselves,
so that every individual missed sign contributes to the bound. -/
theorem HiddenSolves.narrow_payoff (ok : HiddenSolves r μ δ w) (hr : 0 < r)
    (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) :
    ∃ F : IncoherentGeometry n m r μ, ∀ σ, 1-δ ≤ ∑ Ω, w Ω * payoff (narrowRect F σ) Ω := by
  have frames (d : ℕ) (lo : r ≤ d) (hi : d < 2*r) :
      Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2) := by
    obtain ⟨F⟩ := localized_frame hr lo
    have two : ⌈(d:ℝ)/r⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
      exact_mod_cast hi.le
    exact ⟨⟨F.U,F.gram,F.leverage,F.blocks,F.disj,
      fun i => (F.size i).trans (by exact_mod_cast two),F.supp⟩⟩
  obtain ⟨U⟩ := stacked_frame hr (hrm.trans hmn) frames
  obtain ⟨V⟩ := localized_frame hr hrm
  obtain ⟨W⟩ := narrow_frame hr hrm hμ
  let k := (n/r)*((r+1)/2)
  let e : Fin k ≃ (Fin (n/r) × Fin ((r+1)/2)) :=
    (Fintype.equivFinOfCardEq (by simp [k])).symm
  let rows (i : Fin k) := U.blocks (e i).1 (e i).2
  let cols (i : Fin k) := V.blocks (e i).2
  let family (σ : Equiv.Perm (Fin m)) :=
    combinedFamily hr hrm hmn (le_refl (1:ℝ)) U (shortPerm hr hrm V σ) e
  let flat : Geometry n m r :=
    ⟨k,(le_max_left n m).trans (family 1).many,rows,cols,
      fun i j ne => U.disj _ _ _ _ (fun h => ne (e.injective h)),
      fun i => by exact_mod_cast V.size (e i).2,e.symm,
      fun a i j ne => by simpa only [cols,Equiv.apply_symm_apply] using V.disj i j ne,
      family,fun σ Ω => by
        change (¬ ∃ i : Fin k, Disjoint Ω (rows i ×ˢ (cols i).map σ.toEmbedding)) ↔ _
        simp only [not_exists,disjoint_observed]⟩
  let narrow (i : Fin k) := W.blocks (e i).2
  let inputs (σ : Equiv.Perm (Fin m)) :=
    combinedFamily hr hrm hmn hμ U (narrowPerm hr hrm hμ W σ) e
  refine ⟨⟨flat,narrow,?_,?_,inputs,?_⟩,?_⟩
  · intro i j h
    exact W.disj _ _ (distinct_labels V (e i).2 (e j).2 h)
  · intro i
    exact_mod_cast W.size (e i).2
  · intro σ Ω
    change (¬ ∃ i : Fin k, Disjoint Ω (rows i ×ˢ (narrow i).map σ.toEmbedding)) ↔ _
    simp only [not_exists,disjoint_observed,flat]

  · intro σ
    exact ok.payoff_bound hr (inputs σ)

end
end MatrixCompletion.Nonadaptive
