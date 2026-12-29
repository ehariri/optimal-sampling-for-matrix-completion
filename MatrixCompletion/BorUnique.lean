import MatrixCompletion.BorModel
import MatrixCompletion.NACUR

/-! # A Borel decision rule on the uniquely completable observations

The admissible matrices and the unequal pairs with the same observations
are σ-compact. Their continuous images give Borel tests for existence
and ambiguity. Restricting to the unique observations, images of open
pieces of the admissible set give the inverse images of the decoder.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Minimax MeasureTheory ProbabilityTheory
attribute [local instance] rectMatSpace rectMatSingleton

namespace UniqueObservation
variable {E : Type} [TopologicalSpace E]

private theorem sigma_inter [T2Space E] {K L : Set E}
    (hK : IsSigmaCompact K) (hL : IsSigmaCompact L) : IsSigmaCompact (K ∩ L) := by
  obtain ⟨A,ha,rfl⟩ := hK
  obtain ⟨B,hb,rfl⟩ := hL
  rw [Set.iUnion_inter]
  refine isSigmaCompact_iUnion _ fun i => ?_
  rw [Set.inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun j => (ha i).inter (hb j)

private theorem sigma_prod {K : Set E} (hK : IsSigmaCompact K) :
    IsSigmaCompact (K ×ˢ K) := by
  obtain ⟨A,ha,rfl⟩ := hK
  rw [← Set.iUnion_prod A A]
  exact isSigmaCompact_iUnion_of_isCompact _ fun j => (ha j.1).prod (ha j.2)

private theorem sigma_measurable [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {K : Set E} (hK : IsSigmaCompact K) : MeasurableSet K := by
  obtain ⟨A,ha,rfl⟩ := hK
  exact MeasurableSet.iUnion fun i => (ha i).measurableSet

private theorem sigma_open [LocallyCompactSpace E] [SecondCountableTopology E]
    {O : Set E} (ho : IsOpen O) : IsSigmaCompact O := by
  letI := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

private theorem sigma_closed [SigmaCompactSpace E] {C : Set E} (hc : IsClosed C) :
    IsSigmaCompact C :=
  isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ C)

/-- Select the unique preimage in a σ-compact class, and use zero elsewhere. -/
theorem selector [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] [Zero E]
    (K : Set E) (hK : IsSigmaCompact K) (f : E → E) (hf : Continuous f) :
    ∃ g : E → E, Measurable g ∧
      ∀ x ∈ K, (∀ z ∈ K, f z = f x → z = x) → g (f x) = x := by
  let bad : Set (E × E) := ((K ×ˢ K) ∩ {p | f p.1 = f p.2}) ∩ {p | p.1 ≠ p.2}
  have hbad : IsSigmaCompact bad :=
    sigma_inter (sigma_inter (sigma_prod hK)
      (sigma_closed (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))))
      (sigma_open (isOpen_ne_fun continuous_fst continuous_snd))
  let D := f '' K \ (f ∘ Prod.fst) '' bad
  have hD : MeasurableSet D :=
    (sigma_measurable (hK.image hf)).diff
      (sigma_measurable (hbad.image (hf.comp continuous_fst)))
  let g (y : E) := if h : y ∈ D then h.1.choose else 0
  have chosen {y} (hy : y ∈ D) : g y ∈ K ∧ f (g y) = y := by
    rw [show g y = _ from dif_pos hy]
    exact hy.1.choose_spec
  have only {y} (hy : y ∈ D) {x} (hx : x ∈ K) (eq : f x = y) : g y = x := by
    obtain ⟨hk,he⟩ := chosen hy
    by_contra ne
    exact hy.2 ⟨(g y,x),⟨⟨⟨hk,hx⟩,he.trans eq.symm⟩,ne⟩,he⟩
  refine ⟨g,measurable_of_isOpen ?_,?_⟩
  · intro O ho
    have pre : g ⁻¹' O = (D ∩ f '' (K ∩ O)) ∪
        (Dᶜ ∩ ((fun _ : E => (0:E)) ⁻¹' O)) := by
      ext y
      by_cases hy : y ∈ D
      · simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hy,
          not_true_eq_false,false_and,or_false,true_and]
        refine ⟨fun h => ⟨g y,⟨(chosen hy).1,h⟩,(chosen hy).2⟩,?_⟩
        rintro ⟨x,⟨hx,hO⟩,eq⟩
        rwa [only hy hx eq]
      · simp [hy,g]
    rw [pre]
    exact (hD.inter (sigma_measurable ((sigma_inter hK (sigma_open ho)).image hf))).union
      (hD.compl.inter (ho.measurableSet.preimage measurable_const))
  · intro x hx uniq
    refine only ⟨⟨x,hx,rfl⟩,?_⟩ hx rfl
    rintro ⟨⟨u,v⟩,⟨⟨⟨hu,hv⟩,he⟩,ne⟩,eq⟩
    exact ne ((uniq u hu eq).trans (uniq v hv (he.symm.trans eq)).symm)

variable {n m r : ℕ}

local instance matBorel : BorelSpace (Mat n m) :=
  inferInstanceAs (BorelSpace (Fin n → Fin m → ℝ))
local instance matLC : LocallyCompactSpace (Mat n m) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin m → ℝ))
local instance matSC : SecondCountableTopology (Mat n m) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))

/-- Matrices admitting a compact SVD of the given rank form a σ-compact set. -/
theorem sigma_svd (n m r : ℕ) :
    IsSigmaCompact {X : Mat n m | Nonempty (CompactSVD X r)} := by
  let T := Mat n r × Mat m r × (Fin r → ℝ)
  let U : T → Mat n r := Prod.fst
  let V : T → Mat m r := fun p => p.2.1
  let d : T → Fin r → ℝ := fun p => p.2.2
  have cu : Continuous U := continuous_fst
  have cv : Continuous V := continuous_fst.comp continuous_snd
  have cd : Continuous d := continuous_snd.comp continuous_snd
  let C : Set T := {p | (U p).transpose * U p = 1} ∩ {p | (V p).transpose * V p = 1}
  let O : Set T := {p | ∀ i, 0 < d p i}
  let X (p : T) := U p * Matrix.diagonal (d p) * (V p).transpose
  have cx : Continuous X := (cu.matrix_mul cd.matrix_diagonal).matrix_mul cv.matrix_transpose
  have closed : IsClosed C :=
    (isClosed_eq (cu.matrix_transpose.matrix_mul cu) continuous_const).inter
      (isClosed_eq (cv.matrix_transpose.matrix_mul cv) continuous_const)
  have op : IsOpen O := by
    unfold O
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp cd)
  have eq : {Y : Mat n m | Nonempty (CompactSVD Y r)} = X '' (C ∩ O) := by
    ext Y
    constructor
    · rintro ⟨S⟩
      exact ⟨(S.U,S.V,S.σ),⟨⟨S.orthU,S.orthV⟩,S.positive⟩,S.reconstruct.symm⟩
    · rintro ⟨p,⟨⟨gu,gv⟩,pos⟩,rfl⟩
      exact ⟨⟨U p,V p,d p,gu,gv,pos,rfl⟩⟩
  rw [eq]
  exact (sigma_inter (sigma_closed closed) (sigma_open op)).image cx

theorem continuous_projection (Ω : Sample n m) : Continuous (sampleProj Ω) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : (i,j) ∈ Ω
  · simp only [sampleProj,h,if_true]
    exact continuous_id.matrix_elem i j
  · simp only [sampleProj,h,if_false]
    exact continuous_const

private theorem for_mask (r : ℕ) (Ω : Sample n m) :
    ∃ A : BorRule n m, ∀ X : Mat n m, CompactSVD X r →
      SameRankUnique r Ω X → A.success Ω X = 1 := by
  obtain ⟨g,mg,good⟩ := selector _ (sigma_svd n m r) _ (continuous_projection Ω)
  let A : BorRule n m := ⟨Kernel.deterministic g mg,inferInstance⟩
  refine ⟨A,fun X S uniq => ?_⟩
  have eq : g (sampleProj Ω X) = X := by
    apply good X ⟨S⟩
    rintro Y ⟨T⟩ h
    refine uniq Y T ?_
    rintro ⟨i,j⟩ hij
    simpa [sampleProj,hij] using congrFun (congrFun h i) j
  simp [BorRule.success,A,Kernel.deterministic_apply,eq,Measure.real]

end UniqueObservation

/-- A rank-specific Borel decoder attains unit success on every mask
that determines the target among matrices of the same rank. -/
theorem bor_unique (n m r : ℕ) :
    ∃ A : Sample n m → BorRule n m, ∀ Ω X, CompactSVD X r →
      SameRankUnique r Ω X → (A Ω).success Ω X = 1 := by
  choose A h using fun Ω : Sample n m => UniqueObservation.for_mask r Ω
  exact ⟨A,h⟩

end
end MatrixCompletion.Nonadaptive
