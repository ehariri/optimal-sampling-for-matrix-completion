import Mathlib

/-! # Survival of a finite family of regular zeros under a common perturbation -/

namespace MatrixCompletion.Nonadaptive
open Filter Topology Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem near_zero (F G : E → E) (g : ContDiff ℝ 1 G)
    (z : E) (zero : F z = 0) (L : E →L[ℝ] E) (df : HasStrictFDerivAt F L z)
    (surj : Function.Surjective L) (U : Set E) (nu : U ∈ 𝓝 z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x ∈ U, F x + t • G x = 0 := by
  let H (v : ℝ × E) := (v.1, F v.2 + v.1 • G v.2)
  have f : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ E) ((0:ℝ),z) :=
    hasStrictFDerivAt_fst
  have s : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ E) ((0:ℝ),z) :=
    hasStrictFDerivAt_snd
  have der := f.prodMk ((df.comp ((0:ℝ),z) s).add
    (f.smul ((g.hasStrictFDerivAt (x:=z) le_rfl).comp ((0:ℝ),z) s)))
  have openH : map H (𝓝 ((0:ℝ),z)) = 𝓝 ((0:ℝ),(0:E)) := by
    rw [show ((0:ℝ),(0:E)) = H (0,z) by simp [H,zero]]
    apply der.map_nhds_eq_of_surj
    apply LinearMap.range_eq_top.mpr
    rintro ⟨t,y⟩
    obtain ⟨u,hu⟩ := surj (y - t • G z)
    exact ⟨(t,u), by simp [hu]⟩
  have hn : {v : ℝ × E | v.2 ∈ U} ∈ 𝓝 ((0:ℝ),z) := continuousAt_snd nu
  have mem := image_mem_map (m:=H) hn
  rw [openH] at mem
  have lim : Tendsto (fun t : ℝ => (t,(0:E))) (𝓝[>] 0) (𝓝 ((0:ℝ),(0:E))) :=
    Tendsto.prodMk_nhds (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds) tendsto_const_nhds
  filter_upwards [lim mem] with t ht
  obtain ⟨⟨s,x⟩,hx,eq⟩ := ht
  change (s,F x + s • G x) = (t,0) at eq
  obtain ⟨rfl,root⟩ := Prod.mk.inj eq
  exact ⟨x,hx,root⟩

/-- All regular zeros in a finite test persist as distinct real solutions
after one common positive perturbation. -/
theorem bor_perturb (F G : E → E) (g : ContDiff ℝ 1 G) (S : Finset E)
    (zero : ∀ z ∈ S, F z = 0)
    (reg : ∀ z ∈ S, ∃ L : E →L[ℝ] E, HasStrictFDerivAt F L z ∧ Function.Surjective L) :
    ∃ t : ℝ, 0 < t ∧ ∃ y : ↥S → E, Function.Injective y ∧
      ∀ i, F (y i) + t • G (y i) = 0 := by
  obtain ⟨U,hU,disj⟩ := S.finite_toSet.t2_separation
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : ↥S, ∃ x ∈ U i, F x + t • G x = 0 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨L,df,surj⟩ := reg i i.property
    exact near_zero F G g i (zero i i.property) L df surj _ ((hU i).2.mem_nhds (hU i).1)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,all⟩ := (pos.and ev).exists
  choose y hy root using all
  refine ⟨t,ht,y,?_,root⟩
  intro i j eq
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp (disj i.property j.property ne) (hy i) (eq.symm ▸ hy j)

end MatrixCompletion.Nonadaptive
