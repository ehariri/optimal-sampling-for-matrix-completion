import MatrixCompletion.NAApproxCross
import MatrixCompletion.NAHidden

/-! # Minimax mask budgets with upper bounds on leverage

Each supplied vector dominates the corresponding true scores and has mass
at most αr. The mask law and decoder must work for every matrix compatible
with the supplied vectors. Constant vectors include the entire α-incoherent
class, so every successful plan yields an oracle-free experiment on that class.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage

variable {n m r : ℕ} {α δ b : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {w : Weight n m} {d : Model}

/-- Compatibility with at least one compact SVD implies nonnegative bounds. -/
def EnvelopeRealized (r : ℕ) (u : Fin n → ℝ) (v : Fin m → ℝ) : Prop :=
  ∃ X : Mat n m, ∃ S : CompactSVD X r,
    (∀ i, (scores S).1 i ≤ u i) ∧ ∀ j, (scores S).2 j ≤ v j

/-- A common finite record law and a common randomized decision rule for all
matrices whose scores are bounded by the two specified vectors. -/
def EnvelopeSolves (r : ℕ) (δ : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (w : Weight n m) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ E : Sample n m → Prop, chance w E = ∑ t, if E (f t) then p t else 0) ∧
    ∃ A : RectDecoder β n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
        rectRecordRisk univ f p A X ≤ δ

/-- The count k is common to all supplied vectors for designs of fixed size. -/
def EnvelopeFeasible (d : Model) (n m r : ℕ) (α δ b : ℝ) : Prop :=
  ∃ k : ℕ, ∀ (u : Fin n → ℝ) (v : Fin m → ℝ),
    (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r → EnvelopeRealized r u v →
    ∃ w : Weight n m, IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧ EnvelopeSolves r δ u v w

def envelopeBudget (d : Model) (n m r : ℕ) (α δ : ℝ) : ℝ :=
  sInf {b | EnvelopeFeasible d n m r α δ b}

/-- Reference rates for ranks two and above. -/
def envelopeRate (d : Model) (n m r : ℕ) (α δ : ℝ) : ℝ :=
  match d with
  | .bernoulli | .successive => min (↑(n*m) : ℝ) (α * dimRate n m r δ)
  | .joint | .fixed => hiddenRate n m r α δ
  | .deterministic => ↑(n*m)

theorem envelope_nuclear_solves (hw : IsLaw w)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r,
      (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
        1 - δ ≤ chance w (fun Ω => UniqueRecovery Ω X)) :
    EnvelopeSolves r δ u v w := by
  refine ⟨Sample n m,inferInstance,id,w,hw.1,hw.2,fun _ => rfl,decisionRule id,?_⟩
  intro X S hu hv
  exact (decision_records univ id w (fun x _ => hw.1 x) hw.2 X).trans
    (sub_le_comm.mp (h X S hu hv))

/-- Evaluating any feasible plan at the pair of constant bounds yields a
single experiment valid on the whole incoherence class. -/
theorem EnvelopeFeasible.hidden (ok : EnvelopeFeasible d n m r α δ b)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    ∃ (k : ℕ) (w : Weight n m),
      IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧ HiddenSolves r α δ w := by
  let u₀ := fun _ : Fin n => α*r/n
  let v₀ := fun _ : Fin m => α*r/m
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have su : ∑ i, u₀ i ≤ α*r := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).le
  have sv : ∑ j, v₀ j ≤ α*r := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)).le
  have realized : EnvelopeRealized r u₀ v₀ := by
    obtain ⟨F⟩ := incoherent_geometry hr hrm hmn ha
    obtain ⟨x⟩ := (F.family 1).inhabited
    obtain ⟨S,h,_⟩ := (F.family 1).admissible x
    exact ⟨_,S,h⟩
  obtain ⟨k,plan⟩ := ok
  obtain ⟨w,law,allowed,small,β,fin,f,p,hp,mass,marginal,A,good⟩ := plan u₀ v₀ su sv realized
  exact ⟨k,w,law,allowed,small,β,fin,f,p,hp,mass,marginal,A,
    fun X S inc => good X S inc.1 inc.2⟩

/-- The same size can be achieved for every supplied profile by padding the
cross before observations are revealed. -/
theorem envelope_fixed_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    EnvelopeFeasible .fixed n m r α δ (32 * hiddenRate n m r α δ) := by
  let B := 32 * hiddenRate n m r α δ
  let k := min (n*m) ⌊B⌋₊
  have pos := hiddenRate_pos hr hrm hmn ha hd hu
  have b0 : 0 ≤ B := by unfold B; positivity
  refine ⟨k,?_⟩
  intro u v su sv realized
  obtain ⟨X₀,S₀,h₁,h₂⟩ := realized
  let p := fun i => u i / ∑ j, u j
  let q := fun j => v j / ∑ i, v i
  let t := ⌈α*r * Real.log (2*r/δ)⌉₊
  let w := crossLaw p q t
  obtain ⟨hw,bnd,_,_⟩ := approximate_joint_upper S₀ hr hmn ha u v h₁ h₂ su sv hd hu
  have bound (Ω : Sample n m) (nw : w Ω ≠ 0) : Ω.card ≤ k := by
    refine le_min ?_ (Nat.le_floor (bnd Ω nw))
    simpa [Entry] using card_le_univ Ω
  obtain ⟨w',law,fixed,dom⟩ := pad hw (min_le_left _ _) bound
  refine ⟨w',law,fixed,cost_le_of_support law ?_,?_⟩
  · intro Ω h
    rw [fixed Ω h]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le b0)
  · refine ⟨Sample n m,inferInstance,id,w',law.1,law.2,fun _ => rfl,rankDecoder n m r,?_⟩
    intro X S hU hV
    have good := (approximate_joint_upper S hr hmn ha u v hU hV su sv hd hu).2.2.1
    exact (rankDecoder_risk law S).trans
      (sub_le_comm.mp (good.trans (dom _ (sameRank_mono r X))))

theorem envelope_joint_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    EnvelopeFeasible .joint n m r α δ (32 * hiddenRate n m r α δ) := by
  obtain ⟨k,plan⟩ := envelope_fixed_upper hr hrm hmn ha hd hu
  refine ⟨k,?_⟩
  intro u v su sv realized
  obtain ⟨w,hw,_,bound,ok⟩ := plan u v su sv realized
  exact ⟨w,hw,trivial,bound,ok⟩

/-- A lower bound for all mask models, tight up to constants for joint masks. -/
theorem envelope_joint_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (ok : EnvelopeFeasible d n m r α δ b) : hiddenRate n m r α δ / 2^12 < b := by
  obtain ⟨_,w,hw,_,costBound,good⟩ := ok.hidden (by omega) hrm hmn ha
  exact hidden_feasible_lower .mean hr hrm hmn ha hd hu
    ⟨w,hw,(fun h => by cases h),costBound,good⟩

theorem envelope_joint_bounds (d : Model) (hj : d = .joint ∨ d = .fixed)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    hiddenRate n m r α δ / 2^12 ≤ envelopeBudget d n m r α δ ∧
    envelopeBudget d n m r α δ ≤ 32 * hiddenRate n m r α δ := by
  have low : ∀ b ∈ {b | EnvelopeFeasible d n m r α δ b}, hiddenRate n m r α δ / 2^12 ≤ b :=
    fun _ h => (envelope_joint_lower hr hrm hmn ha hd hu (d:=d) h).le
  have good : EnvelopeFeasible d n m r α δ (32 * hiddenRate n m r α δ) := by
    rcases hj with rfl | rfl
    · exact envelope_joint_upper (by omega) hrm hmn ha hd hu
    · exact envelope_fixed_upper (by omega) hrm hmn ha hd hu
  exact ⟨le_csInf ⟨_,good⟩ low, csInf_le ⟨_,fun _ hb => low _ hb⟩ good⟩

end
end MatrixCompletion.Nonadaptive
