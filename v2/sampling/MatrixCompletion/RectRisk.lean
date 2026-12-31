import MatrixCompletion.RectBase
import MatrixCompletion.SamplingBridge
import MatrixCompletion.SamplingDesign

/-! # Hidden signs and minimax risk on rectangular matrices

Pair inputs conditionally on the entire record. In particular an estimator
can use the order and multiplicities of draws with replacement.
-/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset MeasureTheory Classical Sampling

local instance rectMatSpace {n m : ℕ} : MeasurableSpace (Mat n m) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin m → ℝ))
local instance rectMatSingleton {n m : ℕ} : MeasurableSingletonClass (Mat n m) :=
  inferInstanceAs (MeasurableSingletonClass (Fin n → Fin m → ℝ))

/-- The estimator sees the sample record and zero-filled observations.
It may return a random answer according to any output law. -/
abbrev RectDecoder (β : Type*) (n m : ℕ) :=
  β → Mat n m → ProbabilityMeasure (Mat n m)

/-- Failure probability for a fixed input under a finite weighted record law. -/
def rectRecordRisk {β : Type*} {n m : ℕ} (records : Finset β)
    (mask : β → Sample n m) (w : β → ℝ) (A : RectDecoder β n m) (M : Mat n m) : ℝ :=
  ∑ x ∈ records, w x * (1 - (A x (sampleProj (mask x) M) : Measure (Mat n m)).real {M})

/-- Bernoulli and fixed-size records are masks. Independent draws give an ordered tuple. -/
def RectEstimator (d : Design) (n m : ℕ) : Type :=
  match d with
  | .bernoulli _ => RectDecoder (Sample n m) n m
  | .fixed _ => RectDecoder (Sample n m) n m
  | .iid k => RectDecoder (Fin k → Entry n m) n m

/-- Average error on a fixed matrix in each of the three sampling models. -/
def rectRisk (d : Design) (n m : ℕ) : RectEstimator d n m → Mat n m → ℝ :=
  match d with
  | .bernoulli p => rectRecordRisk univ id (bernoulliWeight p)
  | .fixed k =>
    let masks := powersetCard k (univ : Sample n m)
    rectRecordRisk masks id (fun _ => 1 / (masks.card : ℝ))
  | .iid k =>
    let draws := (univ : Finset (Fin k → Entry n m))
    rectRecordRisk draws (fun f => univ.image f) (fun _ => 1 / (draws.card : ℝ))

variable {n m r : ℕ} {μ : ℝ}

theorem rect_records {β : Type*} (F : PairedInputs n m)
    (records : Finset β) (mask : β → Sample n m) (w : β → ℝ)
    (hw : ∀ x ∈ records, 0 ≤ w x) (total : ∑ x ∈ records, w x = 1)
    (q : ℝ) (hit : q = ∑ x ∈ records, if hitsAll F.cells (mask x) then w x else 0)
    (A : RectDecoder β n m) :
    ∃ b : F.states, (1-q)/2 ≤ rectRecordRisk records mask w A (F.matrix b) := by
  letI := F.count
  letI := F.inhabited
  let risk (x : β) (b : F.states) : ℝ :=
    1 - (A x (sampleProj (mask x) (F.matrix b)) : Measure (Mat n m)).real {F.matrix b}
  let N : ℝ := Fintype.card F.states
  have pointwise (x : β) :
      (if hitsAll F.cells (mask x) then 0 else N) ≤ 2 * ∑ b, risk x b := by
    by_cases h : hitsAll F.cells (mask x)
    · rw [if_pos h]
      exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => sub_nonneg.mpr measureReal_le_one)
    rw [if_neg h]
    obtain ⟨i,miss⟩ := not_not.mp h
    have pair (b : F.states) : 1 ≤ risk x b + risk x (F.flip i b) := by
      have obs : sampleProj (mask x) (F.matrix (F.flip i b)) =
          sampleProj (mask x) (F.matrix b) := by
        ext a c
        by_cases hac : (a,c) ∈ mask x
        · simpa only [sampleProj, if_pos hac] using F.same i b (a,c) (disjoint_left.mp miss hac)
        simp [sampleProj,hac]
      let Q : Measure (Mat n m) := A x (sampleProj (mask x) (F.matrix b))
      haveI : IsProbabilityMeasure Q := (A x _).prop
      have dis : Disjoint ({F.matrix b} : Set _) {F.matrix (F.flip i b)} := by
        simpa using F.ne i b
      have bound : Q.real {F.matrix b} + Q.real {F.matrix (F.flip i b)} ≤ 1 := by
        rw [← measureReal_union dis (measurableSet_singleton _)]
        exact measureReal_le_one
      dsimp [risk]
      rw [obs]
      dsimp [Q] at bound
      linarith only [bound]
    have hs := sum_le_sum (s := univ) fun b _ => pair b
    rw [sum_add_distrib, Equiv.sum_comp (F.flip i) (risk x)] at hs
    simpa [N, two_mul] using hs
  have sumBound : N * (1 - q) ≤
      2 * ∑ b, rectRecordRisk records mask w A (F.matrix b) := by
    rw [hit, ← total, ← sum_sub_distrib, mul_sum]
    unfold rectRecordRisk
    rw [sum_comm (f := fun b x => _), mul_sum]
    apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_left (pointwise x) (hw x hx)
    dsimp [risk] at h
    rw [← mul_sum]
    split_ifs at * <;> nlinarith only [h]
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun b _ => bad b)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  dsimp [N] at sumBound
  linarith only [sumBound,h]

private theorem rect_uniform {β : Type*} (F : PairedInputs n m)
    (records : Finset β) (ne : records.Nonempty) (mask : β → Sample n m)
    (q : ℝ) (hit : q =
      (∑ x ∈ records, if hitsAll F.cells (mask x) then (1 : ℝ) else 0) / records.card)
    (A : RectDecoder β n m) :
    ∃ b : F.states,
      (1-q)/2 ≤ rectRecordRisk records mask (fun _ => 1 / (records.card : ℝ)) A (F.matrix b) := by
  refine rect_records F records mask _ (fun _ _ => by positivity) ?_ q ?_ A
  · have pos : (records.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self pos]
  · rw [hit, sum_div]
    apply sum_congr rfl
    intro x _
    split <;> simp

/-- Pairing inputs on each missed set gives a single member of the family
whose error is at least half the probability of missing some set. -/
theorem paired_risk (hn : 0 < n) (hm : 0 < m)
    (F : PairedInputs n m) (d : Design) (hd : d.valid (n*m)) (A : RectEstimator d n m) :
    ∃ b : F.states, (1 - d.probability (hitsAll F.cells))/2 ≤ rectRisk d n m A (F.matrix b) := by
  cases d with
  | bernoulli p =>
    change 0 ≤ p ∧ p ≤ 1 at hd
    refine rect_records F univ id (bernoulliWeight p)
      (fun Ω _ => bernoulliWeight_nonneg hd.1 hd.2 Ω) (sum_bernoulliWeight p) _ ?_ A
    exact bernSuccess_eq_eventProbability p _
  | fixed k =>
    change k ≤ n*m at hd
    have ne : (powersetCard k (univ : Sample n m)).Nonempty :=
      powersetCard_nonempty.mpr (by simpa [Entry] using hd)
    refine rect_uniform F _ ne id _ ?_ A
    simp only [Design.probability, fixedSuccess, id_eq, sum_boole, card_powersetCard, card_univ]
  | iid k =>
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    refine rect_uniform F (univ : Finset (Fin k → Entry n m)) univ_nonempty
      (fun f => univ.image f) _ ?_ A
    simp only [Design.probability, iidSuccess, card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow]

/-- For every randomized estimator there is a fixed admissible input with
all singular values one and error at least half the probability of a missed set. -/
theorem rect_pairing (hn : 0 < n) (hm : 0 < m)
    (F : HiddenFamily n m r μ) (d : Design) (hd : d.valid (n*m)) (A : RectEstimator d n m) :
    ∃ X : Mat n m, ∃ S : CompactSVD X r, Incoherent S μ ∧ (∀ i, S.σ i = 1) ∧
      (1 - d.probability (hitsAll F.cells))/2 ≤ rectRisk d n m A X := by
  obtain ⟨b,hb⟩ := paired_risk hn hm F.toPairedInputs d hd A
  obtain ⟨S,hi,hσ⟩ := F.admissible b
  exact ⟨_,S,hi,hσ,hb⟩

end
end MatrixCompletion.Minimax
