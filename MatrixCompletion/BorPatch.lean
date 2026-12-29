import MatrixCompletion.BorPatchProfile
import MatrixCompletion.BorConstantBase

/-! # Smooth families with a common pair of leverage vectors

A local constant-rank chart for the compressed leverage map contains a
slice of dimension at least the parameter count minus the number of scores.
In particular, this construction requires no regular-value assumption.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Leverage Module BorPatch

theorem bor_constant_slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) {U : Set E} (ho : IsOpen U)
    (hne : U.Nonempty) (hf : ContDiffOn ℝ 1 f U) {d : ℕ}
    (room : d + finrank ℝ F ≤ finrank ℝ E) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ V.Nonempty ∧
    ∃ g : (Fin d → ℝ) → E, ContDiffOn ℝ 1 g V ∧ Set.InjOn g V ∧ Set.MapsTo g V U ∧
      ∀ x ∈ V, ∀ y ∈ V, f (g x) = f (g y) := by
  obtain ⟨K,P,hdim,⟨a,ha⟩,_,hU,hP,_,hpar⟩ := bor_constant_chart f ho hne hf
  have hd : d ≤ finrank ℝ K := by omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hd
  let L : (Fin d → ℝ) →L[ℝ] K := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  have hinj : Function.Injective L := hv.fintypeLinearCombination_injective
  let t (x : Fin d → ℝ) : E := a + (L x : E)
  have ht : ContDiff ℝ 1 t := contDiff_const.add (K.subtypeL.comp L).contDiff
  have inj : Function.Injective t := by
    intro x y eq
    exact hinj (Subtype.ext (add_left_cancel eq))
  let V := t ⁻¹' P.source
  have into : Set.MapsTo t V P.source := fun _ hx => hx
  refine ⟨V,P.open_source.preimage ht.continuous,⟨0,?_⟩,P ∘ t,
    hP.comp ht.contDiffOn into, P.injOn.comp inj.injOn into,?_,?_⟩
  · change t 0 ∈ P.source
    simpa [t] using ha
  · exact fun _ hx => hU (P.map_source (into hx))
  · intro x hx y hy
    apply hpar _ (into hx) _ (into hy)
    unfold t
    rw [add_sub_add_left_eq_sub]
    exact K.sub_mem (L x).property (L y).property


/-- There is an injectively parametrized smooth patch of rank-r matrices
with identical leverage scores, of every dimension through the predicted
threshold. -/
theorem bor_patch {n m r d : ℕ} (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : d ≤ r*r + (r-1)*((n-r-1)+(m-r-1))) :
    ∃ (z : Scores n m) (U : Set (Fin d → ℝ)), IsOpen U ∧ U.Nonempty ∧
      ∃ X : (Fin d → ℝ) → Mat n m, Set.InjOn X U ∧
        (∀ i j, ContDiffOn ℝ 1 (fun x => X x i j) U) ∧
        ∀ x ∈ U, ∃ S : CompactSVD (X x) r, scores S = z := by
  have hrn := hrm.trans hmn
  obtain ⟨U,ho,⟨x,hx⟩,g,hg,hi,hm,he⟩ := bor_constant_slice (shortScores hrn hrm)
    (open_domain hrn hrm) (nonempty_domain hrn hrm) (short_smooth hrn hrm)
    (room hrn hrm hr hd)
  obtain ⟨S,hS⟩ := short_svd hrn hrm (hm hx)
  refine ⟨scores S,U,ho,⟨x,hx⟩,BorPatch.point hrn hrm ∘ g,(point_inj hrn hrm).comp hi hm,?_,?_⟩
  · exact fun i j => (point_smooth hrn hrm i j).comp hg hm
  · intro y hy
    obtain ⟨D,hD⟩ := short_svd hrn hrm (hm hy)
    exact ⟨D,cut_inj D S (hD.trans ((he y hy x hx).trans hS.symm))⟩

end
end MatrixCompletion.Nonadaptive

