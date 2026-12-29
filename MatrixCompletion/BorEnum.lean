import MatrixCompletion.BorUnique

/-! # Measurable enumeration of uniformly finite observation fibers

Isolating a candidate in a basic open set produces a countable family of
measurable selectors. We then keep only the first valid candidate at each
step, removing its graph before selecting the next candidate.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical TopologicalSpace UniqueObservation
namespace FiberEnumeration
open private UniqueObservation.sigma_inter UniqueObservation.sigma_open
  UniqueObservation.sigma_measurable from MatrixCompletion.BorUnique

variable {E : Type} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [T2Space E] [MeasurableSpace E] [BorelSpace E] [Zero E]

private theorem candidates (S : Set (E × E)) (hS : IsSigmaCompact S)
    (fin : ∀ y : E, Set.Finite {x | (y,x) ∈ S}) :
    ∃ f : ℕ → E → E, (∀ i, Measurable (f i)) ∧
      ∀ y x : E, (y,x) ∈ S → ∃ i, f i y = x := by
  obtain ⟨B,cnt,_,basis⟩ := exists_countable_basis E
  obtain ⟨U,hU,_⟩ := basis.exists_subset_of_mem_open
    (Set.mem_univ (0:E)) isOpen_univ
  obtain ⟨O,rfl⟩ := cnt.exists_eq_range ⟨U,hU⟩
  let piece (i : ℕ) := S ∩ Prod.snd ⁻¹' O i
  have sig (i) : IsSigmaCompact (piece i) := UniqueObservation.sigma_inter hS
    (UniqueObservation.sigma_open ((basis.isOpen (Set.mem_range_self i)).preimage continuous_snd))
  let proj : E × E → E × E := fun p => (p.1,0)
  have cont : Continuous proj := continuous_fst.prodMk continuous_const
  choose g mg ok using fun i => UniqueObservation.selector (piece i) (sig i) proj cont
  refine ⟨fun i y => (g i (y,0)).2,
    fun i => measurable_snd.comp ((mg i).comp (measurable_id.prodMk measurable_const)), ?_⟩
  intro y x mem
  let others := {t : E | (y,t) ∈ S} \ {x}
  have op : IsOpen othersᶜ := (fin y).diff.isClosed.isOpen_compl
  have avoid : x ∈ othersᶜ := fun hc => hc.2 rfl
  obtain ⟨_,⟨i,rfl⟩,inside,sep⟩ := basis.exists_subset_of_mem_open avoid op
  refine ⟨i, congrArg Prod.snd (ok i (y,x) ⟨mem,inside⟩ ?_)⟩
  rintro ⟨a,b⟩ ⟨pair,near⟩ eq
  have ay : a = y := congrArg Prod.fst eq
  subst a
  have bx : b = x := by_contra fun ne => sep near ⟨pair,ne⟩
  rw [bx]

omit [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [T2Space E] [BorelSpace E] [Zero E] in
private theorem first (S : Set (E × E)) (hs : MeasurableSet S)
    (f : ℕ → E → E) (mf : ∀ i, Measurable (f i))
    (cover : ∀ y x : E, (y,x) ∈ S → ∃ i, f i y = x) :
    ∃ g : E → E, Measurable g ∧ ∀ y x : E, (y,x) ∈ S → (y,g y) ∈ S := by
  let valid (i : ℕ) := {y : E | (y, f i y) ∈ S}
  let live := ⋃ i, valid i
  have vm (i) : MeasurableSet (valid i) := hs.preimage (measurable_id.prodMk (mf i))
  have lm : MeasurableSet live := MeasurableSet.iUnion vm
  let p (i : ℕ) (y : E) := y ∈ valid i ∨ y ∉ live
  have mp (i) : MeasurableSet {y | p i y} := (vm i).union lm.compl
  have existsIndex (y : E) : ∃ i, p i y := by
    by_cases h : y ∈ live
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    exact ⟨0,Or.inr h⟩
  refine ⟨_,Measurable.find mf mp existsIndex,?_⟩
  intro y x hx
  obtain ⟨i,rfl⟩ := cover y x hx
  exact (Nat.find_spec (existsIndex y)).resolve_right
    (fun h => h (Set.mem_iUnion.mpr ⟨i,hx⟩))

omit [LocallyCompactSpace E] [Zero E] in
private theorem truncate {N : ℕ} (f : ℕ → E → E) (mf : ∀ i, Measurable (f i))
    (S : Set (E × E)) (hs : MeasurableSet S)
    (cover : ∀ y x : E, (y,x) ∈ S → ∃ i, f i y = x)
    (cap : ∀ y : E, ∀ F : Finset E, (∀ x ∈ F, (y,x) ∈ S) → F.card ≤ N) :
    ∃ L : Fin N → E → E, (∀ i, Measurable (L i)) ∧
      ∀ y x : E, (y,x) ∈ S → ∃ i, L i y = x := by
  induction N generalizing S with
  | zero =>
    refine ⟨fun _ => id, fun _ => measurable_id, fun y x hx => ?_⟩
    have bound := cap y {x} (by simpa using hx)
    simp at bound
  | succ N ih =>
    obtain ⟨g,mg,good⟩ := first S hs f mf cover
    let T := S \ {p | p.2 = g p.1}
    have diag : MeasurableSet {p : E × E | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have mt : MeasurableSet T := hs.diff
      (diag.preimage (measurable_snd.prodMk (mg.comp measurable_fst)))
    have ct (y : E) (F : Finset E) (mem : ∀ x ∈ F, (y,x) ∈ T) : F.card ≤ N := by
      rcases F.eq_empty_or_nonempty with e | ⟨x,hx⟩
      · simp [e]
      have ne : g y ∉ F := fun h => (mem _ h).2 rfl
      have bound := cap y (insert (g y) F) (by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact good y x (mem _ hx).1
        · exact (mem _ ht).1)
      rw [Finset.card_insert_of_notMem ne] at bound
      exact Nat.le_of_succ_le_succ bound
    obtain ⟨L,ml,all⟩ := ih T mt (fun y x h => cover y x h.1) ct
    refine ⟨Fin.cons g L, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact mg
      | succ j => simpa using ml j
    · intro y x hx
      by_cases eq : x = g y
      · exact ⟨0,eq.symm⟩
      obtain ⟨i,hi⟩ := all y x ⟨hx,eq⟩
      exact ⟨i.succ, by simpa using hi⟩

/-- Finite tests suffice for the cardinality premise. The functions cover
all members of each fiber, with arbitrary padding if there are fewer than N. -/
theorem enumerate {N : ℕ} (S : Set (E × E)) (hs : IsSigmaCompact S)
    (cap : ∀ y : E, ∀ F : Finset E, (∀ x ∈ F, (y,x) ∈ S) → F.card ≤ N) :
    ∃ L : Fin N → E → E, (∀ i, Measurable (L i)) ∧
      ∀ y x : E, (y,x) ∈ S → ∃ i, L i y = x := by
  have fin (y) : Set.Finite {x | (y,x) ∈ S} := by
    by_contra infinite
    obtain ⟨F,mem,card⟩ := Set.Infinite.exists_subset_card_eq infinite (N+1)
    exact (Nat.not_succ_le_self N) (card.symm.trans_le (cap y F (fun _ hx => mem hx)))
  obtain ⟨f,mf,cover⟩ := candidates S hs fin
  exact truncate f mf S (UniqueObservation.sigma_measurable hs) cover cap

end FiberEnumeration
end
end MatrixCompletion.Nonadaptive
