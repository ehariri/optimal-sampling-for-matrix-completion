import MatrixCompletion.RectRisk

/-! # One decision rule for every fixed input

The same rule works for all ranks and all incoherence parameters. Its risk
is bounded by the probability that unique nuclear-norm recovery fails.
-/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset MeasureTheory Classical Sampling
attribute [local instance] rectMatSpace rectMatSingleton

variable {n m : ℕ}

/-- Return the unique minimizer when one exists, and zero otherwise. -/
private def decideCompletion (Ω : Sample n m) (Y : Mat n m) : Mat n m :=
  if h : ∃ X, AgreesOn Ω X Y ∧ UniqueRecovery Ω X then h.choose else 0

private theorem decide_correct {Ω : Sample n m} {X : Mat n m} (h : UniqueRecovery Ω X) :
    decideCompletion Ω (sampleProj Ω X) = X := by
  have obs : AgreesOn Ω X (sampleProj Ω X) := by
    rintro ⟨a,b⟩ hab
    simp [sampleProj, hab]
  have ex : ∃ Z, AgreesOn Ω Z (sampleProj Ω X) ∧ UniqueRecovery Ω Z := ⟨X,obs,h⟩
  rw [decideCompletion, dif_pos ex]
  obtain ⟨agree,unique⟩ := ex.choose_spec
  have eq : AgreesOn Ω ex.choose X := fun e he => (agree e he).trans (obs e he).symm
  by_contra ne
  exact lt_asymm (h _ eq ne) (unique _ (fun e he => (eq e he).symm) (Ne.symm ne))

variable {β : Type*}

def decisionRule (mask : β → Sample n m) : RectDecoder β n m :=
  fun x Y => ⟨Measure.dirac (decideCompletion (mask x) Y), inferInstance⟩

theorem decision_records (records : Finset β) (mask : β → Sample n m)
    (w : β → ℝ) (hw : ∀ x ∈ records, 0 ≤ w x) (total : ∑ x ∈ records, w x = 1)
    (X : Mat n m) :
    rectRecordRisk records mask w (decisionRule mask) X ≤
      1 - ∑ x ∈ records, if UniqueRecovery (mask x) X then w x else 0 := by
  rw [← total, ← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  by_cases h : UniqueRecovery (mask x) X
  · have mass :
        (decisionRule mask x (sampleProj (mask x) X) : Measure (Mat n m)).real {X} = 1 := by
      change (Measure.dirac (decideCompletion (mask x) (sampleProj (mask x) X)) {X}).toReal = 1
      rw [decide_correct h, Measure.dirac_apply_of_mem (Set.mem_singleton X), ENNReal.toReal_one]
    rw [mass, if_pos h, sub_self, mul_zero, sub_self]
  · rw [if_neg h, sub_zero]
    exact mul_le_of_le_one_right (hw x hx) (sub_le_self _ measureReal_nonneg)

private theorem decision_uniform (records : Finset β) (ne : records.Nonempty)
    (mask : β → Sample n m) (X : Mat n m) :
    rectRecordRisk records mask (fun _ => 1 / (records.card : ℝ)) (decisionRule mask) X ≤
      1 - (∑ x ∈ records, if UniqueRecovery (mask x) X then (1:ℝ) else 0) / records.card := by
  have pos : (records.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  rw [sum_div]
  simp_rw [ite_div, zero_div]
  apply decision_records records mask _ (fun _ _ => by positivity)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self pos]

/-- One estimator realizes the recovery guarantee simultaneously as a risk bound
for every input. The success event itself may depend on the input. -/
theorem rect_decision (hn : 0 < n) (hm : 0 < m) (d : Design) (hd : d.valid (n*m)) :
    ∃ A : RectEstimator d n m, ∀ X : Mat n m,
      rectRisk d n m A X ≤ 1 - d.probability (fun Ω => UniqueRecovery Ω X) := by
  cases d with
  | bernoulli p =>
    change 0 ≤ p ∧ p ≤ 1 at hd
    refine ⟨decisionRule id, fun X => ?_⟩
    rw [Design.probability, bernSuccess_eq_eventProbability]
    exact decision_records univ id (bernoulliWeight p)
      (fun Ω _ => bernoulliWeight_nonneg hd.1 hd.2 Ω) (sum_bernoulliWeight p) X
  | fixed k =>
    change k ≤ n*m at hd
    have ne : (powersetCard k (univ : Sample n m)).Nonempty :=
      powersetCard_nonempty.mpr (by simpa [Entry] using hd)
    refine ⟨decisionRule id, fun X => ?_⟩
    simpa only [rectRisk, Design.probability, fixedSuccess, id_eq, sum_boole, card_powersetCard, card_univ]
      using decision_uniform _ ne id X
  | iid k =>
    haveI : NeZero n := ⟨hn.ne'⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    let mask (f : Fin k → Entry n m) := univ.image f
    refine ⟨decisionRule mask, fun X => ?_⟩
    simpa only [rectRisk, Design.probability, iidSuccess, card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow] using decision_uniform univ univ_nonempty mask X

end
end MatrixCompletion.Minimax
