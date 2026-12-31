import MatrixCompletion.NAProfile
import MatrixCompletion.NAPad
import MatrixCompletion.NAUniformCross

/-! # An incoherence class without a leverage oracle

One distribution of records and one decoder must work for the entire class.
A record may refine its mask. The size guarantee can be in expectation or
can require every mask with positive probability to have the very same size.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax

inductive HiddenModel
  | mean
  | fixed
  deriving DecidableEq, Repr

variable {n m r : ℕ} {μ δ b : ℝ} {w : Weight n m}

/-- The experiment has no access to either singular frame or its row energies. -/
def HiddenSolves (r : ℕ) (μ δ : ℝ) (w : Weight n m) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ E : Sample n m → Prop, chance w E = ∑ t, if E (f t) then p t else 0) ∧
    ∃ A : RectDecoder β n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      Incoherent S μ → rectRecordRisk univ f p A X ≤ δ

/-- In the fixed model the cost is the common cardinality of all supported masks. -/
def HiddenFeasible (d : HiddenModel) (n m r : ℕ) (μ δ b : ℝ) : Prop :=
  ∃ w : Weight n m, IsLaw w ∧ (d = .fixed → ∃ k, Fixed w k) ∧
    cost w ≤ b ∧ HiddenSolves r μ δ w

def hiddenBudget (d : HiddenModel) (n m r : ℕ) (μ δ : ℝ) : ℝ :=
  sInf {b | HiddenFeasible d n m r μ δ b}

def hiddenRate (n m r : ℕ) (μ δ : ℝ) : ℝ :=
  min (↑(n*m) : ℝ) (μ * ↑(r*n) * Real.log ((r:ℝ)/δ))

theorem hiddenRate_pos (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) : 0 < hiddenRate n m r μ δ := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have lg := Real.log_pos ((one_lt_div hd).mpr (by linarith : δ < r))
  unfold hiddenRate
  positivity

/-- In the absence of scores there is no common-profile condition on the inputs. -/
theorem HiddenSolves.hits (ok : HiddenSolves r μ δ w) (F : HiddenFamily n m r μ) :
    1 - 2*δ ≤ chance w (hitsAll F.cells) := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨b,low⟩ := rect_records F.toPairedInputs univ f p (fun t _ => hp t)
    mass _ (law (hitsAll F.cells)) A
  obtain ⟨S,inc,_⟩ := F.admissible b
  linarith only [low,hA _ S inc]

/-- Enlarge the uniform cross to a fixed cardinality. Both the sampling and the
rank-constrained decoder are common to every target in the incoherence class. -/
theorem hidden_feasible_upper (d : HiddenModel) (hr : 0 < r) (hrm : r ≤ m)
    (hmn : m ≤ n) (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    HiddenFeasible d n m r μ δ (32 * hiddenRate n m r μ δ) := by
  let B := 32 * hiddenRate n m r μ δ
  let k := min (n*m) ⌊B⌋₊
  have pos := hiddenRate_pos hr hrm hmn hμ hd hu
  have b0 : 0 ≤ B := by unfold B; positivity
  obtain ⟨w,hw,bnd,good⟩ := uniform_joint_upper hr hrm hmn hμ hd hu
  have bound (Ω : Sample n m) (nw : w Ω ≠ 0) : Ω.card ≤ k := by
    refine le_min ?_ (Nat.le_floor (bnd Ω nw))
    simpa [Entry] using card_le_univ Ω
  obtain ⟨v,hv,fixed,dom⟩ := pad hw (min_le_left _ _) bound
  refine ⟨v,hv,fun _ => ⟨k,fixed⟩,cost_le_of_support hv ?_,?_⟩
  · intro Ω nv
    rw [fixed Ω nv]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le b0)
  · refine ⟨Sample n m,inferInstance,id,v,hv.1,hv.2,fun _ => rfl,rankDecoder n m r,?_⟩
    intro X S inc
    exact (rankDecoder_risk hv S).trans
      (sub_le_comm.mp ((good X S inc).trans (dom _ (sameRank_mono r X))))

end
end MatrixCompletion.Nonadaptive
