import MatrixCompletion.LeadBase

/-! # Attainment of optimal success at every nonnegative budget -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r d : ℕ} {b q ε : ℝ}

private abbrev Cube (n m : ℕ) := Entry n m → Set.Icc (0:ℝ) 1

private theorem closed_exists_cube (P : ℝ → Cube n m → Prop)
    (h : IsClosed {u : ℝ × Cube n m | P u.1 u.2}) :
    IsClosed {q : ℝ | ∃ x : Cube n m, P q x} := by
  have eq : {q : ℝ | ∃ x : Cube n m, P q x} =
      Prod.fst '' {u : ℝ × Cube n m | P u.1 u.2} := by
    ext q
    exact ⟨fun ⟨x,hx⟩ => ⟨(q,x),hx,rfl⟩,fun ⟨u,hu,hq⟩ => hq ▸ ⟨u.2,hu⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ h

/-- Finite-family success levels for a common vector of inclusion probabilities. -/
def bernLevels (b : ℝ) (F : Finset (Mat n m)) : Set ℝ :=
  {q | ∃ p : Entry n m → ℝ, (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ 1) ∧
    (∑ e, p e) ≤ b ∧ ∀ G ⊆ F, ObservationCut (bern p) q G}

theorem bernLevels_closed (b : ℝ) (F : Finset (Mat n m)) :
    IsClosed (bernLevels b F) := by
  let P (q : ℝ) (x : Cube n m) := (∑ e, (x e : ℝ)) ≤ b ∧
    ∀ G ⊆ F, ObservationCut (bern (fun e => x e)) q G
  have eq : bernLevels b F = {q : ℝ | ∃ x : Cube n m, P q x} := by
    ext q
    exact ⟨fun ⟨p,hp,up,h⟩ => ⟨fun e => ⟨p e,hp e,up e⟩,h⟩,
      fun ⟨x,h⟩ => ⟨fun e => x e,fun e => (x e).property.1,fun e => (x e).property.2,h⟩⟩
  rw [eq]
  apply closed_exists_cube
  unfold P
  rw [Set.setOf_and]
  simp only [Set.setOf_forall,ObservationCut]
  apply IsClosed.inter
  · exact isClosed_le (continuous_finset_sum _ fun e => by fun_prop) continuous_const
  refine isClosed_iInter fun G => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (continuous_finset_sum _ fun Ω => ?_)
  unfold bern
  fun_prop

private theorem bern_closed (n m r : ℕ) (b : ℝ) :
    IsClosed {q : ℝ | BernCuts n m r (1-q) b} := by
  unfold BernCuts
  simp only [Set.setOf_forall,sub_sub_cancel]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun F =>
    isClosed_iInter fun _ => bernLevels_closed b F

private theorem bern_set_bdd (n m r : ℕ) (b : ℝ) :
    BddAbove {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Feasible .bernoulli n m r (1-q) b} :=
  ⟨1,fun _ h => h.2.1⟩

/-- The success supremum is attained, including at b=0. -/
theorem bern_maximum (n m r : ℕ) (hb : 0 ≤ b) :
    IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Feasible .bernoulli n m r (1-q) b}
      (bernValue n m r b) := by
  let S := {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Feasible .bernoulli n m r (1-q) b}
  have eq : S = Set.Icc 0 1 ∩ {q : ℝ | BernCuts n m r (1-q) b} := by
    ext q
    exact ⟨fun ⟨hq,qu,ok⟩ => ⟨⟨hq,qu⟩,(bern_iff_cuts (sub_le_self _ hq)).mp ok⟩,
      fun ⟨⟨hq,qu⟩,ok⟩ => ⟨hq,qu,(bern_iff_cuts (sub_le_self _ hq)).mpr ok⟩⟩
  have closed : IsClosed S := eq ▸ (isClosed_Icc.inter (bern_closed n m r b))
  have ne : S.Nonempty := by
    rw [eq]
    refine ⟨0,⟨le_rfl,zero_le_one⟩,fun z _ F _ =>
      ⟨fun _ => 0,fun _ => le_rfl,fun _ => zero_le_one,by simpa using hb,?_⟩⟩
    intro G _
    unfold ObservationCut
    rw [sub_sub_cancel,zero_mul]
    exact sum_nonneg fun A _ => mul_nonneg
      ((bern_law _ (fun _ => le_rfl) (fun _ => zero_le_one)).1 A) (Nat.cast_nonneg _)
  have bd := bern_set_bdd n m r b
  exact ⟨closed.csSup_mem ne bd,fun _ h => le_csSup bd h⟩

/-- Success and the budget threshold are exact inverses in the order sense. -/
theorem bernValue_iff (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (qu : q ≤ 1) :
    q ≤ bernValue n m r b ↔ budget .bernoulli n m r (1-q) ≤ b := by
  rw [bern_threshold hr hrm hmn (sub_nonneg.mpr qu) (sub_le_self _ hq)]
  have best := bern_maximum n m r hb
  refine ⟨fun le => ?_,fun cuts => best.2 ⟨hq,qu,(bern_iff_cuts (sub_le_self _ hq)).mpr cuts⟩⟩
  intro z hz F good
  obtain ⟨p,hp,up,cost,pass⟩ :=
    (bern_iff_cuts (sub_le_self _ best.1.1)).mp best.1.2.2 z hz F good
  refine ⟨p,hp,up,cost,fun G sub => ?_⟩
  have hit := pass G sub
  unfold ObservationCut at hit ⊢
  rw [sub_sub_cancel] at hit ⊢
  exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans hit

end
end MatrixCompletion.Nonadaptive
