import MatrixCompletion.CutClassification

/-! # Borel kernels for independent inclusion

Measurability is required in the observed real values only. Each score
profile has its own law and decoder. The finite record can refine the mask.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

/-- A decision at a fixed record is a Markov kernel on the space of real matrices. -/
structure BorRule (n m : ℕ) where
  kernel : Kernel (Mat n m) (Mat n m)
  markov : IsMarkovKernel kernel

attribute [instance] BorRule.markov

def BorRule.success (A : BorRule n m) (Ω : Sample n m) (X : Mat n m) : ℝ :=
  (A.kernel (sampleProj Ω X)).real {X}

theorem BorRule.nonneg (A : BorRule n m) (Ω : Sample n m) (X : Mat n m) :
    0 ≤ A.success Ω X := ENNReal.toReal_nonneg

theorem BorRule.le_one (A : BorRule n m) (Ω : Sample n m) (X : Mat n m) :
    A.success Ω X ≤ 1 := measureReal_le_one

theorem measurable_projection (Ω : Sample n m) : Measurable (sampleProj Ω) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : (i,j) ∈ Ω
  · simp only [sampleProj,h,if_true]
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  · simp only [sampleProj,h,if_false]
    exact measurable_const

/-- Finite records are as in Solves. The success inequality is termwise
in the actual target, including targets of prior mass zero. -/
def BorSolves (r : ℕ) (δ : ℝ) (z : Scores n m) (w : Weight n m) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ E : Sample n m → Prop,
      chance w E = ∑ t, if E (f t) then p t else 0) ∧
    ∃ A : β → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S = z → 1-δ ≤ ∑ t, p t * (A t).success (f t) X

def BorFeasible (n m r : ℕ) (δ b : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ b ∧ BorSolves r δ z w

def borBudget (n m r : ℕ) (δ : ℝ) : ℝ :=
  sInf {b | BorFeasible n m r δ b}

theorem BorSolves.solves {z : Scores n m} {w : Weight n m} (h : BorSolves r δ z w) :
    Solves r δ z w := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,ok⟩ := h
  refine ⟨β,fin,f,p,hp,mass,law,fun t y => ⟨(A t).kernel y,inferInstance⟩,?_⟩
  intro X S hz
  unfold rectRecordRisk
  simp only [mul_sub,mul_one,sum_sub_distrib,mass]
  exact sub_le_comm.mp (ok X S hz)

theorem BorFeasible.feasible (h : BorFeasible n m r δ b) : Feasible .bernoulli n m r δ b := by
  refine ⟨0,fun z hz => ?_⟩
  obtain ⟨w,hw,i,c,a⟩ := h z hz
  exact ⟨w,hw,i,c,a.solves⟩

theorem bor_mask {z : Scores n m} {w : Weight n m} (hw : IsLaw w)
    (A : Sample n m → BorRule n m)
    (ok : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
      1-δ ≤ ∑ Ω, w Ω * (A Ω).success Ω X) :
    BorSolves r δ z w := ⟨Sample n m,inferInstance,id,w,hw.1,hw.2,fun _ => rfl,A,ok⟩

def copyRule (n m : ℕ) : BorRule n m :=
  ⟨Kernel.deterministic id measurable_id,inferInstance⟩

theorem copy_success (X : Mat n m) : (copyRule n m).success univ X = 1 := by
  have h : sampleProj univ X = X := by ext i j; simp [sampleProj]
  unfold BorRule.success copyRule
  simp [h,Kernel.deterministic_apply,Measure.real]

theorem bor_full (n m r : ℕ) (hd : 0 ≤ δ) : BorFeasible n m r δ ↑(n*m) := by
  intro z _
  refine ⟨point univ,point_law _,point_independent _,by simp [point_cost,Entry],
    bor_mask (point_law _) (fun _ => copyRule n m) ?_⟩
  intro X S hz
  simpa [point,copy_success] using (sub_le_self (1:ℝ) hd)

theorem bor_nonneg {z : Scores n m} (hz : Realized r z)
    (h : BorFeasible n m r δ b) : 0 ≤ b := by
  obtain ⟨w,hw,_,bound,_⟩ := h z hz
  exact (sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)).trans bound

theorem bor_le {z : Scores n m} (hz : Realized r z)
    (h : BorFeasible n m r δ b) : borBudget n m r δ ≤ b :=
  csInf_le (show BddBelow {x | BorFeasible n m r δ x} from
    ⟨0,fun _ ok => bor_nonneg hz ok⟩) h

theorem bern_le_bor (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) : budget .bernoulli n m r δ ≤ borBudget n m r δ :=
  le_csInf ⟨_,bor_full _ _ _ hd⟩ fun _ h =>
    (bern_minimum hr hrm hmn hd hu).2 h.feasible

end
end MatrixCompletion.Nonadaptive
