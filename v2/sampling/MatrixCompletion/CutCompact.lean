import MatrixCompletion.CutFinite
import MatrixCompletion.CutNecessary
import MatrixCompletion.CutDecoder
import MatrixCompletion.CutBase

/-! # From finite tests to an exact criterion on each entire score profile

Compactness is used twice. First a single decoder works for all targets
at a fixed law. Then a single vector of inclusion probabilities works
for all finite tests at a fixed profile.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r : ℕ} {δ b : ℝ} {z : Scores n m} {w : Weight n m}

private theorem cut_limit {T : Type} [TopologicalSpace T] [CompactSpace T]
    (C : Finset (Mat n m) → Set T)
    (closed : ∀ F, IsClosed (C F)) (mono : Antitone C)
    (finite : ∀ F, InProfile r z F → (C F).Nonempty) :
    ∃ x, ∀ F, InProfile r z F → x ∈ C F := by
  let I := {F : Finset (Mat n m) // InProfile r z F}
  letI : Nonempty I := ⟨⟨∅,fun _ h => False.elim (notMem_empty _ h)⟩⟩
  let D : I → Set T := fun F => C F.val
  have dir : Directed (· ⊇ ·) D := by
    intro F G
    have hu : InProfile r z (F.val ∪ G.val) := by
      intro X h
      exact (mem_union.mp h).elim (F.property X) (G.property X)
    exact ⟨⟨_,hu⟩,mono subset_union_left,mono subset_union_right⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D dir (fun F => finite _ F.property) (fun F => (closed F.val).isCompact)
      (fun F => closed F.val)
  exact ⟨x,fun F hF => Set.mem_iInter.mp hx ⟨F,hF⟩⟩

private abbrev UnitBox := Set.Icc (0:ℝ) 1
private abbrev Allocation (n m : ℕ) := Mat n m → Sample n m → UnitBox

private def constraints (w : Weight n m) (q : ℝ) (F : Finset (Mat n m)) :
    Set (Allocation n m) :=
  {a | (∀ X ∈ F, q ≤ ∑ Ω, (a X Ω : ℝ)) ∧
    (∀ Ω Y (G : Finset (Mat n m)), (∀ X ∈ G, sampleProj Ω X = Y) →
      ∑ X ∈ G, (a X Ω : ℝ) ≤ w Ω)}

private theorem constraints_closed (w : Weight n m) (q : ℝ) (F : Finset (Mat n m)) :
    IsClosed (constraints w q F) := by
  unfold constraints
  rw [Set.setOf_and]
  simp only [Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_finset_sum _ fun Ω => by fun_prop)
  · exact isClosed_iInter fun Ω => isClosed_iInter fun Y => isClosed_iInter fun G =>
      isClosed_iInter fun _ => isClosed_le (continuous_finset_sum _ fun X => by fun_prop)
        continuous_const

/-- The sufficiency direction gives a decoder using just the mask and its values. -/
theorem cut_mask_solves (hw : IsLaw w) (hu : δ ≤ 1)
    (h : ∀ G, InProfile r z G → ObservationCut w (1-δ) G) :
    ∃ A : Minimax.RectDecoder (Sample n m) n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S = z → maskRisk w A X ≤ δ := by
  have mono : Antitone (constraints w (1-δ)) := by
    intro F G sub a ha
    exact ⟨fun X hx => ha.1 X (sub hx),ha.2⟩
  have one (F) (good : InProfile r z F) : (constraints w (1-δ) F).Nonempty := by
    obtain ⟨a,nn,hit,cap⟩ := cut_finite F w _ hw (sub_nonneg.mpr hu)
      (fun G sub => h G fun X hx => good X (sub hx))
    have bound (X : Mat n m) (Ω : Sample n m) : a X Ω ≤ 1 := by
      have lo := cap Ω (sampleProj Ω X) {X} (by simp)
      rw [sum_singleton] at lo
      exact lo.trans ((single_le_sum (f:=w) (fun i _ => hw.1 i) (mem_univ Ω)).trans hw.2.le)
    exact ⟨fun X Ω => ⟨a X Ω,nn X Ω,bound X Ω⟩,hit,cap⟩
  obtain ⟨a,ha⟩ := cut_limit _ (constraints_closed w (1-δ)) mono one
  refine cut_mask_decoder hw (fun X Ω => (a X Ω : ℝ)) (fun X Ω => (a X Ω).property.1) ?_
    (ha ∅ (fun _ h => False.elim (notMem_empty _ h))).2
  intro X S eq
  have good : InProfile r z {X} := by
    intro Y hy
    rw [mem_singleton.mp hy]
    exact ⟨S,eq⟩
  exact (ha {X} good).1 X (mem_singleton_self X)

/-- Exact decoding criterion at an arbitrary fixed mask law. Necessity
permits a refined record. Sufficiency constructs a mask-only decoder. -/
theorem solves_iff_cuts (hw : IsLaw w) (hu : δ ≤ 1) :
    Solves r δ z w ↔ ∀ G, InProfile r z G → ObservationCut w (1-δ) G := by
  refine ⟨fun ok G hz => ok.cut G hz,fun h => ?_⟩
  obtain ⟨A,ok⟩ := cut_mask_solves hw hu h
  exact mask_solves hw A ok

private abbrev VectorBox (n m : ℕ) := Entry n m → UnitBox

private def tests (b q : ℝ) (F : Finset (Mat n m)) : Set (VectorBox n m) :=
  {p | (∑ e, (p e : ℝ)) ≤ b ∧ ∀ G ⊆ F, ObservationCut (bern (fun e => p e)) q G}

private theorem tests_closed (b q : ℝ) (F : Finset (Mat n m)) :
    IsClosed (tests b q F) := by
  unfold tests
  rw [Set.setOf_and]
  simp only [Set.setOf_forall,ObservationCut]
  apply IsClosed.inter
  · exact isClosed_le (continuous_finset_sum _ fun e => by fun_prop) continuous_const
  · refine isClosed_iInter fun G => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finset_sum _ fun Ω => ?_)
    unfold bern
    fun_prop

/-- Every finite family can select its own inclusion vector. Compactness
then gives one vector, followed by a common decoder, for the entire score
profile. This is a necessary and sufficient budget test at any rank. -/
theorem bern_iff_cuts (hu : δ ≤ 1) :
    Feasible .bernoulli n m r δ b ↔ BernCuts n m r δ b := by
  constructor
  · rintro ⟨_,plan⟩ z hz F good
    obtain ⟨w,hw,hi,hb,ok⟩ := plan z hz
    obtain ⟨p,hp,up,rfl⟩ := independent_iff.mp hi
    rw [bern_cost] at hb
    exact ⟨p,hp,up,hb,fun G sub => ok.cut G fun X hx => good X (sub hx)⟩
  · intro h
    refine ⟨0,fun z hz => ?_⟩
    have mono : Antitone (tests (n:=n) (m:=m) b (1-δ)) := by
      intro F G sub p hp
      exact ⟨hp.1,fun H hH => hp.2 H (hH.trans sub)⟩
    have one (F) (good : InProfile r z F) : (tests b (1-δ) F).Nonempty := by
      obtain ⟨p,hp,up,hb,pass⟩ := h z hz F good
      exact ⟨fun e => ⟨p e,hp e,up e⟩,hb,pass⟩
    obtain ⟨p,hp⟩ := cut_limit _ (tests_closed b (1-δ)) mono one
    let u (e) := (p e : ℝ)
    have lo (e) : 0 ≤ u e := (p e).property.1
    have up (e) : u e ≤ 1 := (p e).property.2
    have hw := bern_law u lo up
    refine ⟨bern u,hw,bern_independent u lo up,?_,(solves_iff_cuts hw hu).mpr ?_⟩
    · rw [bern_cost]
      exact (hp ∅ (fun _ he => False.elim (notMem_empty _ he))).1
    · exact fun G good => (hp G good).2 G (Subset.refl _)

end
end MatrixCompletion.Nonadaptive
