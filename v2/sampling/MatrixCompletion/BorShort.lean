import MatrixCompletion.BorModel

/-! # Borel decisions on short records and at fixed size -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

def BorShort (n m r k : ℕ) (q : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
      (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
      ∃ A : β → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
        scores S = z → q ≤ ∑ t, if (f t).card ≤ k then p t * (A t).success (f t) X else 0

def BorFixed (n m r k : ℕ) (q : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ w : Weight n m, IsLaw w ∧ Fixed w k ∧ BorSolves r (1-q) z w

def BorFirst (n m r k : ℕ) : Prop :=
  IsLeast {j : ℕ | ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ BorFixed n m r j q} k

def BorRule.restrict (A : BorRule n m) (Ω : Sample n m) : BorRule n m :=
  ⟨A.kernel.comap (sampleProj Ω) (measurable_projection Ω),inferInstance⟩

theorem BorRule.restrict_success (A : BorRule n m) {Ω T : Sample n m} (h : Ω ⊆ T)
    (X : Mat n m) : (A.restrict Ω).success T X = A.success Ω X := by
  have e : sampleProj Ω (sampleProj T X) = sampleProj Ω X := by
    ext i j
    by_cases h' : (i,j) ∈ Ω
    · simp [sampleProj,h',h h']
    · simp [sampleProj,h']
  simp [BorRule.success,BorRule.restrict,Kernel.comap_apply,e]

theorem BorShort.fixed {q : ℝ} (h : BorShort n m r d q) (hd : d ≤ n*m) :
    BorFixed n m r d q := by
  intro z hz
  obtain ⟨β,fin,f,p,hp,mass,A,ok⟩ := h z hz
  have room : d ≤ (univ : Sample n m).card := by simpa [Entry] using hd
  have enlarge (t : β) : ∃ T : Sample n m, T.card = d ∧ ((f t).card ≤ d → f t ⊆ T) := by
    by_cases ht : (f t).card ≤ d
    · obtain ⟨T,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) ht room
      exact ⟨T,sz,fun _ => sub⟩
    obtain ⟨T,_,_,sz⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) room
    exact ⟨T,sz,fun h' => (ht h').elim⟩
  choose g size sub using enlarge
  let w : Weight n m := fun T => ∑ t, if g t = T then p t else 0
  refine ⟨w,⟨fun _ => sum_nonneg fun t _ => ite_nonneg (hp t) le_rfl,?_⟩,?_,
    β,fin,g,p,hp,mass,?_,fun t => (A t).restrict (f t),?_⟩
  · unfold w
    rw [sum_comm]
    simpa [sum_ite_eq] using mass
  · intro T hT
    by_contra ne
    apply hT
    refine sum_eq_zero fun t _ => if_neg ?_
    exact fun e => ne (e ▸ size t)
  · intro E
    unfold chance w
    rw [← sum_filter,sum_comm]
    simp [sum_ite_eq]
  intro X S hs
  rw [sub_sub_cancel]
  refine (ok X S hs).trans (sum_le_sum fun t _ => ?_)
  by_cases ht : (f t).card ≤ d
  · rw [if_pos ht,BorRule.restrict_success _ (sub t ht)]
  rw [if_neg ht]
  exact mul_nonneg (hp t) (BorRule.nonneg _ _ _)

theorem BorFixed.feasible {q : ℝ} (h : BorFixed n m r d q) :
    Feasible .fixed n m r (1-q) d := by
  refine ⟨d,fun z hz => ?_⟩
  obtain ⟨w,hw,f,s⟩ := h z hz
  exact ⟨w,hw,f,(fixed_cost hw f).le,s.solves⟩

theorem BorFixed.short {q : ℝ} (h : BorFixed n m r d q) : BorShort n m r d q := by
  intro z hz
  obtain ⟨w,hw,fix,β,fin,f,p,hp,mass,law,A,ok⟩ := h z hz
  have zero : ∑ t, (if (f t).card ≠ d then p t else 0) = 0 := by
    refine Eq.trans ?_ ((law (fun T => T.card ≠ d)).symm.trans ?_)
    · refine sum_congr rfl fun t _ => ?_
      by_cases h : (f t).card ≠ d <;> simp [h]
    refine sum_eq_zero fun T _ => ?_
    split
    · next ne => exact Classical.byContradiction (fun h => ne (fix T h))
    · rfl
  refine ⟨β,fin,f,p,hp,mass,A,fun X S hs => ?_⟩
  have low := ok X S hs
  rw [sub_sub_cancel] at low
  refine low.trans (sum_le_sum fun t _ => ?_)
  split
  · exact le_rfl
  · next gt =>
    have ht := single_le_sum (f:= fun t => if (f t).card ≠ d then p t else 0)
      (fun u _ => ite_nonneg (hp u) le_rfl) (mem_univ t)
    simp only [zero,if_pos (ne_of_gt (lt_of_not_ge gt))] at ht
    simp [le_antisymm ht (hp t)]

end
end MatrixCompletion.Nonadaptive
