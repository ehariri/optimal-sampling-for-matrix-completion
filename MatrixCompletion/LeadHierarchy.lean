import MatrixCompletion.LeadValue

/-! # The hierarchy of budgets for tests with bounded family size -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
open private Cube closed_exists_cube from MatrixCompletion.LeadValue
variable {n m r : ℕ} {q : ℝ}

/-- Success level q must be certified for every family of at most h targets
with one vector of inclusion probabilities for that family. -/
def BernSized (n m r : ℕ) (q : ℝ) (h : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ z : Scores n m, Realized r z → ∀ F : Finset (Mat n m),
    InProfile r z F → F.card ≤ h → q ∈ bernLevels b F

def bernSizeBudget (n m r : ℕ) (q : ℝ) (h : ℕ) :=
  sInf {b | BernSized n m r q h b}

private theorem sized_closed (n m r h : ℕ) (q : ℝ) :
    IsClosed {b | BernSized n m r q h b} := by
  unfold BernSized
  rw [Set.setOf_and]
  simp only [Set.setOf_forall]
  refine IsClosed.inter isClosed_Ici (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun F => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
  let P (b : ℝ) (x : Cube n m) := (∑ e, (x e : ℝ)) ≤ b ∧
    ∀ G ⊆ F, ObservationCut (bern (fun e => x e)) q G
  have eq : {b | q ∈ bernLevels b F} = {b : ℝ | ∃ x : Cube n m, P b x} := by
    ext b
    exact ⟨fun ⟨p,hp,up,h⟩ => ⟨fun e => ⟨p e,hp e,up e⟩,h⟩,
      fun ⟨x,h⟩ => ⟨fun e => x e,fun e => (x e).property.1,fun e => (x e).property.2,h⟩⟩
  rw [eq]
  apply closed_exists_cube
  unfold P
  rw [Set.setOf_and]
  simp only [Set.setOf_forall,ObservationCut]
  apply IsClosed.inter
  · exact isClosed_le (continuous_finset_sum _ fun e => by fun_prop) continuous_fst
  refine isClosed_iInter fun G => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_finset_sum _ fun Ω => ?_)
  unfold bern
  fun_prop

private theorem sized_pass (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hq : 0 ≤ q) (qu : q ≤ 1) (h : ℕ) :
    BernSized n m r q h (budget .bernoulli n m r (1-q)) := by
  have cut := (bern_threshold hr hrm hmn (sub_nonneg.mpr qu) (sub_le_self _ hq)).mp le_rfl
  obtain ⟨D⟩ := geometry hr hrm hmn
  have hz := flat_realized (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm)
    (D.family (Equiv.refl _))
  obtain ⟨p,hp,_,cost,_⟩ := cut _ hz ∅ (by simp [InProfile])
  refine ⟨(sum_nonneg fun e _ => hp e).trans cost,fun z hz F hf _ => ?_⟩
  simpa only [sub_sub_cancel] using cut z hz F hf

/-- Each truncated set of constraints has a minimum budget. -/
theorem bernSize_minimum (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hq : 0 ≤ q) (qu : q ≤ 1) (h : ℕ) :
    IsLeast {b | BernSized n m r q h b} (bernSizeBudget n m r q h) := by
  have bd : BddBelow {b | BernSized n m r q h b} := ⟨0,fun _ good => good.1⟩
  exact ⟨(sized_closed n m r h q).csInf_mem ⟨_,sized_pass hr hrm hmn hq qu h⟩ bd,
    fun _ good => csInf_le bd good⟩

/-- The nondecreasing sequence of finite-test budgets has the original
minimum budget as its supremum. -/
theorem bernSize_sup (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hq : 0 ≤ q) (qu : q ≤ 1) :
    Monotone (bernSizeBudget n m r q) ∧
      IsLUB (Set.range (bernSizeBudget n m r q)) (budget .bernoulli n m r (1-q)) := by
  have least := bernSize_minimum hr hrm hmn hq qu
  refine ⟨?_,?_,?_⟩
  · intro i j ij
    exact (least i).2 ⟨(least j).1.1,fun z hz F hf hi => (least j).1.2 z hz F hf (hi.trans ij)⟩
  · rintro _ ⟨i,rfl⟩
    exact (least i).2 (sized_pass hr hrm hmn hq qu i)
  · intro b ub
    refine (bern_threshold hr hrm hmn (sub_nonneg.mpr qu) (sub_le_self _ hq)).mpr ?_
    intro z hz F hf
    obtain ⟨p,hp,up,cost,ok⟩ := (least F.card).1.2 z hz F hf le_rfl
    rw [sub_sub_cancel]
    exact ⟨p,hp,up,cost.trans (ub ⟨F.card,rfl⟩),ok⟩

end
end MatrixCompletion.Nonadaptive
