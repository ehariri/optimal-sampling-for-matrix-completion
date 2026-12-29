import MatrixCompletion.NAClass
import MatrixCompletion.NARows

/-! # Two reductions for expected budgets -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ : ℝ} {w : Weight n m}

/-- Every row sign must be observed, simultaneously, with high probability. -/
theorem row_cost (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hw : IsLaw w) (good : Solves r δ (flat n m r) w) :
    (1-2*δ)*n ≤ cost w := by
  obtain ⟨F,⟨e,cells⟩,admissible⟩ := row_family hr (hrm.trans hmn) hrm
  have low := good.hits F fun a => by
    obtain ⟨S,eq,_⟩ := admissible a
    exact ⟨S,eq⟩
  refine (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg n)).trans ?_
  rw [chance,sum_mul]
  refine sum_le_sum fun Ω _ => ?_
  by_cases hit : hitsAll F.cells Ω
  · rw [if_pos hit]
    have cover : Ω.image Prod.fst = univ := by
      refine eq_univ_of_forall fun x => ?_
      let i := e.symm x
      obtain ⟨⟨a,c⟩,he,hc⟩ := not_disjoint_iff.mp
        (show ¬Disjoint Ω (F.cells i) from fun dis => hit ⟨i,dis⟩)
      rw [cells,mem_product,mem_singleton] at hc
      exact mem_image.mpr ⟨(a,c),he,by simpa [i] using hc.1⟩
    have size : n ≤ Ω.card := by simpa [cover] using (card_image_le (s:=Ω) (f:=Prod.fst))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (hw.1 Ω)
  rw [if_neg hit,zero_mul]
  exact mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)

/-- Average over the hidden permutation first. An affine upper bound on
success for each mask absorbs the large masks at their expected cost. -/
theorem averaged_obstruction {ι : Type} [Fintype ι] [Nonempty ι] {T : ℝ}
    (E : ι → Sample n m → Prop) (hd : 0 < δ) (hT : 0 < T) (hw : IsLaw w)
    (small : cost w ≤ T/4) (good : ∀ i, 1-2*δ ≤ chance w (E i))
    (bound : ∀ Ω : Sample n m, (Ω.card : ℝ) ≤ T →
      (∑ i, if E i Ω then (1:ℝ) else 0) / Fintype.card ι ≤ 1 - 7*δ/2) : False := by
  let a := 7*δ/2
  let c : ℝ := Fintype.card ι
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := by unfold a; positivity
  have each (Ω : Sample n m) :
      (∑ i, if E i Ω then (1:ℝ) else 0) ≤ c * ((1-a)+(a/T)*Ω.card) := by
    by_cases h : (Ω.card:ℝ) ≤ T
    · rw [mul_comm c]
      exact ((div_le_iff₀ hc).mp (bound Ω h)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc.le)
    have one : 1 ≤ (1-a)+(a/T)*Ω.card := by
      have aux := mul_le_mul_of_nonneg_left (le_of_not_ge h) (div_pos ha hT).le
      rw [div_mul_cancel₀ _ hT.ne'] at aux
      linarith
    calc
      _ ≤ ∑ _ : ι, (1:ℝ) := sum_le_sum fun i _ => by split <;> norm_num
      _ = c := by simp [c]
      _ ≤ _ := le_mul_of_one_le_right hc.le one
  have total : c * (1 - 2*δ) ≤ c * ((1-a)+(a/T)*cost w) := by
    calc
      _ = ∑ _ : ι, (1 - 2*δ) := by simp [c,mul_sub]
      _ ≤ ∑ i, chance w (E i) := sum_le_sum fun i _ => good i
      _ = ∑ Ω, w Ω * (∑ i, if E i Ω then (1:ℝ) else 0) := by
        unfold chance
        rw [sum_comm]
        simp only [mul_sum,mul_ite,mul_one,mul_zero]
      _ ≤ ∑ Ω, w Ω * (c * ((1-a)+(a/T)*Ω.card)) :=
          sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (each Ω) (hw.1 Ω)
      _ = ∑ Ω, (c * (1-a) * w Ω + c * (a/T) * (w Ω * Ω.card)) :=
          sum_congr rfl fun Ω _ => by ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hw.2,cost]; ring
  have aux := mul_le_mul_of_nonneg_left small (div_pos ha hT).le
  rw [← mul_div_assoc,div_mul_cancel₀ _ hT.ne'] at aux
  have ht := le_of_mul_le_mul_left total hc
  unfold a at ht aux
  linarith only [ht,aux,hd]

end
end MatrixCompletion.Nonadaptive
