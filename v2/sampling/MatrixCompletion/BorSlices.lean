import MatrixCompletion.BorCategory
import MatrixCompletion.BorShort

/-! # Local fibers exclude success on a residual set

The sections argument avoids a change of variables for the prior. It
requires only an open coordinate change and one free real coordinate.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

open Filter TopologicalSpace
abbrev PatchDomain (d : ℕ) := Fin d → ℝ

def HasFreeCoordinate (F : PatchDomain d → Fin r → ℝ) (U : Set (PatchDomain d)) : Prop :=
  ∃ (W : Submodule ℝ (PatchDomain d)) (A : Set W) (B : Set ℝ)
    (P : OpenPartialHomeomorph (W × ℝ) (PatchDomain d)),
    IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
    P.source = A ×ˢ B ∧ P.target ⊆ U ∧
    ∀ a ∈ A, ∀ s ∈ B, ∀ t ∈ B, F (P (a,s)) = F (P (a,t))

/-- A convenient statement of the local constant rank step. -/
def FreeCoordinates (d : ℕ) : Prop :=
  ∀ {k : ℕ} (F : PatchDomain d → Fin k → ℝ), k < d →
    ∀ {U : Set (PatchDomain d)}, IsOpen U → U.Nonempty → ContDiffOn ℝ 1 F U →
      HasFreeCoordinate F U

private theorem misses_atom {Y : ℝ → Mat n m} {B : Set ℝ}
    (inj : Set.InjOn Y B) (P : Measure (Mat n m)) [IsProbabilityMeasure P] :
    ∀ᶠ t in residual ℝ, t ∈ B → P.real {Y t} = 0 := by
  have cnt : Set.Countable {x : Mat n m | 0 < P {x}} :=
    Measure.countable_meas_level_set_pos (μ := P) measurable_id
  have i : Function.Injective (fun x : B => Y x) :=
    fun a b e => Subtype.ext (inj a.2 b.2 e)
  have count := (cnt.preimage i).image (fun x : B => x.val)
  refine (residual_avoid_countable count).mono fun t ht hB => ?_
  have hz : P {Y t} = 0 := by
    apply le_antisymm _ bot_le
    exact not_lt.mp fun h => ht ⟨⟨t,hB⟩,h,rfl⟩
  simp [Measure.real,hz]

private theorem slice_zero (hc : FreeCoordinates d) {U : Set (PatchDomain d)}
    (ho : IsOpen U) (X : PatchDomain d → Mat n m)
    (inj : Set.InjOn X U) (hd : ∀ i j, ContDiffOn ℝ 1 (fun x => X x i j) U)
    (Ω : Sample n m) (short : Ω.card < d) (A : BorRule n m) :
    ∀ᶠ x in residual (PatchDomain d), x ∈ U → A.success Ω (X x) = 0 := by
  let F : PatchDomain d → Fin Ω.card → ℝ := fun x a =>
    let e := (Ω.equivFin.symm a).val
    X x e.1 e.2
  let Y : PatchDomain d → Mat n m := U.piecewise X (fun _ => 0)
  have my : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hh := (hd i j).continuousOn.measurable_piecewise
      (continuousOn_const (c := (0:ℝ))) ho.measurableSet
    convert hh using 1
    funext x
    by_cases hx : x ∈ U <;> simp [Y,hx]
  have ms := measurableSet_lt (measurable_const (a := (0:ℝ)))
    ((A.measurable_success Ω).comp my)
  obtain ⟨V,hv,heq⟩ := ms.residualEq_isOpen
  have eq := eventuallyEq_set.mp heq
  suffices dis : ¬ (U ∩ V).Nonempty by
    refine eq.mono fun x hx hu => le_antisymm (not_lt.mp ?_) (A.nonneg _ _)
    intro hp
    apply dis
    refine ⟨x,hu,hx.mp ?_⟩
    simpa [Y,hu] using hp
  intro ne
  obtain ⟨W,B,C,P,bo,bn,co,cn,src,tgt,constant⟩ :=
    hc F short (ho.inter hv) ne (contDiffOn_pi.mpr
      fun i => (hd _ _).mono Set.inter_subset_left)
  have sub (a : W) (ha : a ∈ B) (t : ℝ) (ht : t ∈ C) : (a,t) ∈ P.source := by
    rw [src]
    exact ⟨ha,ht⟩
  have pull := residual_partial P (show {x | x ∈ {a | 0 < A.success Ω (Y a)} ↔ x ∈ V}
    ∈ residual _ from eq)
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hs := mem_curry_iff.mp (residual_sections pull)
  obtain ⟨a,ha,good⟩ := (dense_of_mem_residual hs).inter_open_nonempty B bo bn
  obtain ⟨s,hs'⟩ := cn
  let Z (t : ℝ) := X (P (a,t))
  have hin : Set.InjOn Z C := by
    intro t ht u hu e
    have st := sub a ha t ht
    have su := sub a ha u hu
    exact congrArg Prod.snd (P.injOn st su (inj (tgt (P.map_source st)).1
      (tgt (P.map_source su)).1 e))
  have miss := misses_atom hin (A.kernel (sampleProj Ω (Z s)))
  obtain ⟨t,ht,ok,fail⟩ := (dense_of_mem_residual
    (Filter.Eventually.and (show ∀ᶠ t in residual ℝ, (a,t) ∈ P.source →
      ((0 < A.success Ω (Y (P (a,t)))) ↔ P (a,t) ∈ V) from good) miss)).inter_open_nonempty C co ⟨s,hs'⟩
  have hit := tgt (P.map_source (sub a ha t ht))
  have win : 0 < A.success Ω (Z t) := by
    simpa [Z,Y,hit.1] using (ok (sub a ha t ht)).mpr hit.2
  have e : sampleProj Ω (Z t) = sampleProj Ω (Z s) := by
    ext i j
    by_cases h : (i,j) ∈ Ω
    · have h' := congrFun (constant a ha t ht s hs') (Ω.equivFin ⟨(i,j),h⟩)
      simpa [sampleProj,h,Z,F] using h'
    simp [sampleProj,h]
  unfold BorRule.success at win
  rw [e,fail ht] at win
  exact lt_irrefl _ win

/-- One common smooth patch forces the fixed count for even an arbitrarily
small positive uniform success guarantee. This argument uses no prior. -/
theorem patch_fixed_lower (hc : FreeCoordinates d) {U : Set (PatchDomain d)}
    (ho : IsOpen U) (hne : U.Nonempty) (X : PatchDomain d → Mat n m)
    (inj : Set.InjOn X U) (hd : ∀ i j, ContDiffOn ℝ 1 (fun x => X x i j) U)
    {z : Scores n m} (profile : ∀ x ∈ U, ∃ S : CompactSVD (X x) r, scores S = z)
    {k : ℕ} {q : ℝ} (hq : 0 < q) (ok : BorFixed n m r k q) : d ≤ k := by
  by_contra! hk
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨β,fin,f,p,hp,mass,A,good⟩ := ok.short z ⟨X x₀,profile x₀ h₀⟩
  have all : ∀ᶠ x in residual (PatchDomain d), ∀ t, (f t).card ≤ k →
      x ∈ U → (A t).success (f t) (X x) = 0 := by
    apply Filter.eventually_all.mpr
    intro t
    by_cases ht : (f t).card ≤ k
    · exact (slice_zero hc ho X inj hd _ (ht.trans_lt hk) (A t)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ht h).elim
  obtain ⟨x,hx,fail⟩ := (dense_of_mem_residual all).inter_open_nonempty U ho ⟨x₀,h₀⟩
  obtain ⟨S,hS⟩ := profile x hx
  have g := good _ S hS
  apply hq.not_ge
  refine g.trans (le_of_eq (sum_eq_zero fun t _ => ?_))
  by_cases ht : (f t).card ≤ k
  · simp [ht,fail t ht hx]
  simp [ht]

end
end MatrixCompletion.Nonadaptive
