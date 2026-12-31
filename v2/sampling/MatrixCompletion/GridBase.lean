import MatrixCompletion.CutBase

/-! # Lower bounds from arbitrarily fine finite grids

A mask of size d yields at most K^d distinct observations if each entry
has at most K possible values. A common score profile makes this a bound
on the degree of every uniform projection inequality.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

variable {n m r d t B a C : ℕ} {c : ℝ}

private theorem grid_observations (F : Finset (Mat n m)) (Ω : Sample n m)
    (each : ∀ e : Entry n m, (F.image (fun X => X e.1 e.2)).card ≤ B) :
    (F.image (sampleProj Ω)).card ≤ B^Ω.card := by
  let boxes (e : ↥Ω) := F.image (fun X => X e.val.1 e.val.2)
  let X (v : ↥Ω → ℝ) : Mat n m :=
    fun i j => if h : (i,j) ∈ Ω then v ⟨(i,j),h⟩ else 0
  calc
    _ ≤ (Fintype.piFinset boxes).card := by
      apply card_le_card_of_surjOn X
      intro Y hY
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hY
      refine ⟨fun e => M e.val.1 e.val.2, Fintype.mem_piFinset.mpr ?_, ?_⟩
      · exact fun _ => mem_image_of_mem _ hM
      · ext i j
        by_cases h : (i,j) ∈ Ω <;> simp [X,sampleProj,h]
    _ = ∏ e, (boxes e).card := Fintype.card_piFinset _
    _ ≤ ∏ _ : ↥Ω, B := prod_le_prod (fun _ _ => Nat.zero_le _) (fun e _ => each e.val)
    _ = _ := by simp

/-- A finite coding cost of C B^a loses at most a powers of the grid size. -/
theorem projection_grid_loss (hc : 0 < c) (bound : ProjectionBound n m r d c)
    (grid : ∀ B : ℕ, 0 < B → ∃ z : Scores n m, ∃ F : Finset (Mat n m),
      InProfile r z F ∧ B^t ≤ C * B^a * F.card ∧
      ∀ e : Entry n m, (F.image (fun X => X e.1 e.2)).card ≤ 2*B) :
    t ≤ a+d := by
  by_contra! lt
  let K := Fintype.card (Sample n m)
  obtain ⟨B,hB⟩ := exists_nat_gt ((C:ℝ)*K*2^d/c)
  have bp : 0 < (B:ℝ) := lt_of_le_of_lt (by positivity) hB
  obtain ⟨z,F,good,size,each⟩ := grid B (Nat.cast_pos.mp bp)
  have upper : c*F.card ≤ (K:ℝ) * (2*B:ℝ)^d := by
    refine (bound z F good).trans ?_
    calc
      _ ≤ ∑ _ : Sample n m, (2*B:ℝ)^d := by
        refine sum_le_sum fun Ω _ => ?_
        split
        · next eq => exact_mod_cast (grid_observations F Ω each).trans_eq (by rw [eq])
        · positivity
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  have lower : (B:ℝ)^(a+d+1) ≤ C * (B:ℝ)^a * F.card := by
    exact_mod_cast (pow_le_pow_right₀ (show 1 ≤ B from Nat.cast_pos.mp bp) lt).trans size
  have bad := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hB) (pow_pos bp (a+d))
  rw [pow_succ, pow_add] at lower
  rw [pow_add] at bad
  rw [mul_pow] at upper
  linarith only [bad,mul_le_mul_of_nonneg_left lower hc.le,
    mul_le_mul_of_nonneg_left upper (show (0:ℝ) ≤ C * (B:ℝ)^a by positivity)]

theorem projection_grid_two (hc : 0 < c) (bound : ProjectionBound n m r d c)
    (grid : ∀ B : ℕ, 0 < B → ∃ z : Scores n m, ∃ F : Finset (Mat n m),
      InProfile r z F ∧ B^t ≤ F.card ∧
      ∀ e : Entry n m, (F.image (fun X => X e.1 e.2)).card ≤ 2*B) :
    t ≤ d := by
  have H : t ≤ 0+d := by
    refine projection_grid_loss (C := 1) hc bound ?_
    simpa using grid
  simpa using H

end MatrixCompletion.Nonadaptive
