import Mathlib

/-!
# A local constant-rank chart

At a point of maximal differential rank we split the derivative using an
arbitrary generalized inverse. In the resulting coordinates the kernel is
constant, so the mean-value theorem gives constancy on parallel slices.
-/

noncomputable section

open Set Filter Module
open scoped Topology

namespace MatrixCompletion.Nonadaptive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem constant_on_parallel {H : E → F} {S : Set E} (hS : Convex ℝ S)
    (K : Submodule ℝ E) (hH : ∀ z ∈ S, DifferentiableAt ℝ H z)
    (hK : ∀ z ∈ S, ∀ v ∈ K, fderiv ℝ H z v = 0)
    (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (hxy : x - y ∈ K) : H x = H y := by
  let g := (AffineMap.lineMap y x : ℝ → E)
  have hg : MapsTo g (Icc 0 1) S := hS.mapsTo_lineMap hy hx
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (H ∘ g) 0 (Icc 0 1) t := by
    intro t ht
    have h := (hH (g t) (hg ht)).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt
      t AffineMap.hasDerivWithinAt_lineMap hg
    rwa [hK _ (hg ht) _ hxy] at h
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun _ => 0)
    hD (C := 0) (fun _ _ => norm_zero.le)
  simpa [g, norm_le_zero_iff, sub_eq_zero] using hbound

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem generalized_inverse (A : E →L[ℝ] F) :
    ∃ L : F →L[ℝ] E, ∀ v, A (L (A v)) = A v := by
  let a := A.toLinearMap
  obtain ⟨b,hb⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨l,hl⟩ := b.exists_extend
  refine ⟨l.toContinuousLinearMap, fun v => ?_⟩
  have h : a.rangeRestrict (l (a v)) = a.rangeRestrict v := by
    change a.rangeRestrict ((l.comp (LinearMap.range a).subtype) (a.rangeRestrict v)) = _
    rw [hl]
    exact LinearMap.congr_fun hb _
  exact congrArg Subtype.val h

private theorem inverse_chart {g : E → E} {U : Set E} {x : E}
    (ho : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 1 g U)
    (hd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x) :
    ∃ P : OpenPartialHomeomorph E E, P.source.Nonempty ∧ Convex ℝ P.source ∧
      P.target ⊆ U ∧ ContDiffOn ℝ 1 P P.source ∧ ContDiffOn ℝ 1 P.symm P.target ∧
      ∀ y ∈ P.source, g (P y) = y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hgc := hg.contDiffAt (ho.mem_nhds hx)
  let R := hgc.toOpenPartialHomeomorph g hd le_rfl
  have hxR : x ∈ R.source := hgc.mem_toOpenPartialHomeomorph_source hd le_rfl
  have hs : g x ∈ R.symm.source := R.map_source hxR
  have hinv : ContDiffAt ℝ 1 R.symm (g x) := hgc.to_localInverse hd le_rfl
  have hpre : R.symm ⁻¹' U ∈ 𝓝 (g x) :=
    hinv.continuousAt.preimage_mem_nhds (ho.mem_nhds (by
      change R.symm (R x) ∈ U
      rwa [R.left_inv hxR]))
  obtain ⟨S, hS, hsm⟩ := hinv.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (R.symm.open_source.mem_nhds hs) (inter_mem hpre hS))
  let P := R.symm.restrOpen (Metric.ball (g x) r) Metric.isOpen_ball
  have hsrc : P.source = Metric.ball (g x) r :=
    inter_eq_right.mpr (fun _ hy => (hb hy).1)
  have hmaps : MapsTo P P.source U := fun _ hy => (hb (hsrc ▸ hy)).2.1
  have htar : P.target ⊆ U := by
    intro z hz
    simpa only [P.right_inv hz] using hmaps (P.map_target hz)
  refine ⟨P, ?_, ?_, htar, ?_, hg.mono htar, fun _ hy => P.left_inv hy⟩
  · rw [hsrc]
    exact ⟨g x, Metric.mem_ball_self hr⟩
  · rw [hsrc]
    exact convex_ball _ _
  · exact hsm.mono (fun _ hy => (hb (hsrc ▸ hy)).2.2)

omit [FiniteDimensional ℝ F] in
private theorem kernel_eq_of_factor {A B : E →L[ℝ] F} {T : F →L[ℝ] F}
    (hfac : T.comp B = A)
    (hle : finrank ℝ (LinearMap.range B.toLinearMap) ≤
      finrank ℝ (LinearMap.range A.toLinearMap)) :
    LinearMap.ker B.toLinearMap = LinearMap.ker A.toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    change B v = 0 at hv
    change A v = 0
    rw [← hfac, ContinuousLinearMap.comp_apply, hv, map_zero]
  · have ha := A.toLinearMap.finrank_range_add_finrank_ker
    have hb := B.toLinearMap.finrank_range_add_finrank_ker
    omega

omit [FiniteDimensional ℝ E] in
private theorem max_rank_point (f : E → F) {U : Set E} (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ y ∈ U,
      finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) ≤
      finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  classical
  let rank (x : E) := finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)
  let p (k : ℕ) := ∃ x ∈ U, rank x = k
  have h (x : E) : rank x ≤ finrank ℝ F := Submodule.finrank_le _
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz,hmax⟩ := Nat.findGreatest_spec (P := p) (h x) ⟨x,hx,rfl⟩
  refine ⟨z,hz,fun y hy => ?_⟩
  change rank y ≤ rank z
  rw [hmax]
  exact Nat.le_findGreatest (P := p) (h y) ⟨y,hy,rfl⟩

/-- On some nonempty open convex chart the fibers contain slices parallel to a
fixed subspace of codimension at most the dimension of the codomain. -/
theorem bor_constant_chart (f : E → F) {U : Set E}
    (ho : IsOpen U) (hne : U.Nonempty) (hf : ContDiffOn ℝ 1 f U) :
    ∃ (K : Submodule ℝ E) (P : OpenPartialHomeomorph E E),
      finrank ℝ E ≤ finrank ℝ K + finrank ℝ F ∧
      P.source.Nonempty ∧ Convex ℝ P.source ∧ P.target ⊆ U ∧
      ContDiffOn ℝ 1 P P.source ∧ ContDiffOn ℝ 1 P.symm P.target ∧
      ∀ x ∈ P.source, ∀ y ∈ P.source, x - y ∈ K → f (P x) = f (P y) := by
  obtain ⟨x,hx,hmax⟩ := max_rank_point f hne
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  obtain ⟨L,hL⟩ := generalized_inverse A
  let g (y : E) := L (f y) + y - L (A y)
  have hg : ContDiffOn ℝ 1 g U :=
    ((L.contDiff.comp_contDiffOn hf).add contDiffOn_id).sub (L.comp A).contDiff.contDiffOn
  have hdf (y) (hy : y ∈ U) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt le_rfl
  have hd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have h : HasFDerivAt f A x := (hdf x hx).hasFDerivAt
    have h' := ((L.hasFDerivAt.comp x h).add (hasFDerivAt_id x)).sub (L.comp A).hasFDerivAt
    rw [add_sub_cancel_left] at h'
    exact h'
  obtain ⟨P,hneP,hcv,hU,hP,hPi,hinv⟩ := inverse_chart ho hx hg hd
  have hdim : finrank ℝ E ≤ finrank ℝ K + finrank ℝ F := by
    have hrk := A.toLinearMap.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_le (LinearMap.range A.toLinearMap)
    unfold K
    omega
  refine ⟨K,P,hdim,hneP,hcv,hU,hP,hPi,?_⟩
  have hdp (y) (hy : y ∈ P.source) : DifferentiableAt ℝ P y :=
    (hP.contDiffAt (P.open_source.mem_nhds hy)).differentiableAt le_rfl
  have hH (y) (hy : y ∈ P.source) : DifferentiableAt ℝ (f ∘ P) y :=
    (hdf _ (hU (P.map_source hy))).comp y (hdp y hy)
  refine constant_on_parallel hcv K hH ?_
  intro y hy v hv
  let B := fderiv ℝ (f ∘ P) y
  have hrank : finrank ℝ (LinearMap.range B.toLinearMap) ≤
      finrank ℝ (LinearMap.range A.toLinearMap) := by
    have hyU := hU (P.map_source hy)
    apply le_trans _ (hmax _ hyU)
    unfold B
    rw [fderiv_comp y (hdf _ hyU) (hdp y hy)]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range
      (fderiv ℝ P y).toLinearMap (fderiv ℝ f (P y)).toLinearMap)
  have hfac : (A.comp L).comp B = A := by
    have heq : A =ᶠ[𝓝 y] (A.comp L) ∘ (f ∘ P) := by
      filter_upwards [P.open_source.mem_nhds hy] with z hz
      change A z = A (L (f (P z)))
      calc
        A z = A (g (P z)) := congrArg A (hinv z hz).symm
        _ = _ := by simp only [g, map_sub, map_add, hL, add_sub_cancel_right]
    exact (((A.comp L).hasFDerivAt.comp y (hH y hy).hasFDerivAt).congr_of_eventuallyEq heq).unique
      A.hasFDerivAt
  change v ∈ LinearMap.ker B.toLinearMap
  rwa [kernel_eq_of_factor hfac hrank]

end MatrixCompletion.Nonadaptive
