import MatrixCompletion.BorConstantBase

/-!
# A one-dimensional constant direction

The parallel slices of a maximal rank chart contain a common line direction
if the target dimension is smaller. Straighten this direction and restrict
the inverse chart to an open product.
-/

noncomputable section

open Set Module

namespace MatrixCompletion.Nonadaptive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem constant_split (K : Submodule ℝ E) (hne : K ≠ ⊥) :
    ∃ (W : Submodule ℝ E) (e : (W × ℝ) ≃L[ℝ] E),
      ∀ (a : W) (s t : ℝ), e (a,s) - e (a,t) ∈ K := by
  have hex : ∃ v ∈ K, v ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.mpr (fun v hv => h v hv))
  obtain ⟨v,hv,hv0⟩ := hex
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ v hv0
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ K := K.smul_mem _ hv
  have hgw : g w = 1 := by
    change g v = ‖v‖ at hg
    rw [show w = ‖v‖⁻¹ • v from rfl, map_smul, hg, smul_eq_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hT : Function.RightInverse T g := by
    intro s
    change g (s • w) = s
    rw [map_smul, hgw, smul_eq_mul, mul_one]
  let W := LinearMap.ker g.toLinearMap
  let e := (ContinuousLinearEquiv.prodComm ℝ W ℝ).trans
    (ContinuousLinearEquiv.equivOfRightInverse g T hT).symm
  refine ⟨W,e,fun a s t => ?_⟩
  have he (z : ℝ) : e (a,z) = T z + (a : E) :=
    ContinuousLinearEquiv.equivOfRightInverse_symm_apply g T hT (z,a)
  rw [he,he,add_sub_add_right_eq_sub]
  exact K.sub_mem (K.smul_mem s hw) (K.smul_mem t hw)

/-- A smooth map with fewer outputs than inputs is constant along the last
coordinate of some nonempty open product chart inside any open domain. -/
theorem bor_constant [FiniteDimensional ℝ E] {k : ℕ} (F : E → Fin k → ℝ)
    (hk : k < finrank ℝ E) {U : Set E} (ho : IsOpen U) (hne : U.Nonempty)
    (hf : ContDiffOn ℝ 1 F U) :
    ∃ (W : Submodule ℝ E) (A : Set W) (B : Set ℝ) (P : OpenPartialHomeomorph (W × ℝ) E),
      IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧ P.source = A ×ˢ B ∧ P.target ⊆ U ∧
      ContDiffOn ℝ 1 P P.source ∧ ContDiffOn ℝ 1 P.symm P.target ∧
      ∀ a ∈ A, ∀ s ∈ B, ∀ t ∈ B, F (P (a,s)) = F (P (a,t)) := by
  obtain ⟨K,Q,hd,⟨x,hx⟩,_,hU,hQ,hQi,hpar⟩ := bor_constant_chart F ho hne hf
  have hK : K ≠ ⊥ := by
    intro h
    rw [Submodule.finrank_eq_zero.mpr h, zero_add, finrank_pi, Fintype.card_fin] at hd
    exact hk.not_ge hd
  obtain ⟨W,e,he⟩ := constant_split K hK
  let R := e.toHomeomorph.toOpenPartialHomeomorph.trans Q
  have hsrc : R.source = e ⁻¹' Q.source := by
    unfold R
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter]
    rfl
  have hx' : e.symm x ∈ R.source := by
    rw [hsrc, mem_preimage, e.apply_symm_apply]
    exact hx
  obtain ⟨A,B,hA,hB,ha,hb,hbox⟩ :=
    isOpen_prod_iff.mp R.open_source (e.symm x).1 (e.symm x).2 hx'
  let P := R.restrOpen (A ×ˢ B) (hA.prod hB)
  have hP : P.source = A ×ˢ B := inter_eq_right.mpr hbox
  have hmaps : MapsTo e (A ×ˢ B) Q.source := by
    rw [hsrc] at hbox
    exact hbox
  have htar : P.target ⊆ Q.target := by
    intro z hz
    have hz' := hmaps (hP ▸ P.map_target hz)
    have hz'' : P (P.symm z) ∈ Q.target := Q.map_source hz'
    rwa [P.right_inv hz] at hz''
  refine ⟨W,A,B,P,hA,⟨_,ha⟩,hB,⟨_,hb⟩,hP,htar.trans hU,?_,?_,?_⟩
  · rw [hP]
    exact hQ.comp e.contDiff.contDiffOn hmaps
  · exact e.symm.contDiff.comp_contDiffOn (hQi.mono htar)
  · intro a ha' s hs t ht
    exact hpar _ (hmaps (show (a,s) ∈ A ×ˢ B from ⟨ha',hs⟩))
      _ (hmaps (show (a,t) ∈ A ×ˢ B from ⟨ha',ht⟩)) (he a s t)

end MatrixCompletion.Nonadaptive
