import MatrixCompletion.BorFiber

/-! # Residual sections of a product and a local open coordinate change -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

open Filter TopologicalSpace

theorem residual_sections {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] :
    (residual X).curry (residual Y) ≤ residual (X × Y) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro s ⟨hs,hd⟩
  apply mem_curry_iff.mpr
  have hb := isBasis_countableBasis Y
  have good : ∀ᶠ x in residual X, ∀ U ∈ countableBasis Y,
      U.Nonempty → (U ∩ (Prod.mk x ⁻¹' s)).Nonempty := by
    apply (eventually_countable_ball (countable_countableBasis Y)).mpr
    intro U hU
    by_cases he : U.Nonempty
    · let T := (Prod.snd ⁻¹' U : Set (X × Y)) ∩ s
      have ho : IsOpen T := ((hb.isOpen hU).preimage continuous_snd).inter hs
      have den : Dense (Prod.fst '' T) := by
        apply dense_iff_inter_open.mpr
        intro V hV hv
        obtain ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ := hd.inter_open_nonempty _
          (hV.prod (hb.isOpen hU)) (hv.prod he)
        exact ⟨x,hx,(x,y),⟨hy,h⟩,rfl⟩
      refine Filter.mem_of_superset (residual_of_dense_open (isOpenMap_fst T ho) den) ?_
      rintro _ ⟨⟨x,y⟩,⟨hy,h⟩,rfl⟩ _
      exact ⟨y,hy,h⟩
    exact Eventually.of_forall fun _ h => (he h).elim
  refine good.mono fun x hx => ?_
  exact residual_of_dense_open (hs.preimage (continuous_const.prodMk continuous_id))
    (hb.dense_iff.mpr hx)

theorem residual_partial {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : OpenPartialHomeomorph X Y) {s : Set Y} (hs : s ∈ residual Y) :
    ∀ᶠ x in residual X, x ∈ P.source → P x ∈ s := by
  obtain ⟨C,ho,hd,hc,sub⟩ := mem_residual_iff.mp hs
  suffices ∀ᶠ x in residual X, ∀ U ∈ C, x ∈ P.source → P x ∈ U from
    this.mono fun x hx h => sub (Set.mem_sInter.mpr fun t ht => hx t ht h)
  refine (eventually_countable_ball hc).mpr fun U hu => ?_
  have den : Dense ((closure P.source)ᶜ ∪ (P.source ∩ P ⁻¹' U)) := by
    refine dense_iff_inter_open.mpr fun V hv he => ?_
    by_cases h : (V ∩ P.source).Nonempty
    · obtain ⟨_,⟨x,⟨hx,hy⟩,rfl⟩,hz⟩ := (hd U hu).inter_open_nonempty _
        (P.isOpen_image_of_subset_source (hv.inter P.open_source) Set.inter_subset_right)
        (h.image P)
      exact ⟨x,hx,.inr ⟨hy,hz⟩⟩
    obtain ⟨x,hx⟩ := he
    exact ⟨x,hx,.inl (fun hh => h (mem_closure_iff.mp hh V hv hx))⟩
  refine Filter.mem_of_superset (residual_of_dense_open
    (isClosed_closure.isOpen_compl.union (P.isOpen_inter_preimage (ho U hu))) den) ?_
  rintro x (hh|hh) h
  · exact (hh (subset_closure h)).elim
  · exact hh.2

theorem residual_avoid_countable {C : Set ℝ} (hc : C.Countable) :
    ∀ᶠ x in residual ℝ, x ∉ C := by
  suffices ∀ᶠ x in residual ℝ, ∀ y ∈ C, x ≠ y from this.mono fun x hx h => hx x h rfl
  exact (eventually_countable_ball hc).mpr fun y _ =>
    residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton y)

end
end MatrixCompletion.Nonadaptive
