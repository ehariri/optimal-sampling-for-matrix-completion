import MatrixCompletion.BorModel
import MatrixCompletion.GridCore

/-! # Exact independent-inclusion budgets for square full rank

A common full-rank profile forces the probability of observing the entire
matrix to be at least the required success. The arithmetic-geometric mean
inequality is sharp for equal inclusion probabilities, and copying the
observed matrix is a Borel rule.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage
variable {n : ℕ} {δ b : ℝ}

private theorem square_scores {X Y : Mat n n} (S : CompactSVD X n)
    (D : CompactSVD Y n) : scores S = scores D := by
  have one (U : Mat n n) (hu : U.transpose * U = 1) (i : Fin n) :
      (∑ j, (U i j)^2) = 1 := by
    have h : U * U.transpose = 1 := Matrix.mul_eq_one_comm.mp hu
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq] using
      congrFun (congrFun h i) i
  exact Prod.ext (funext fun i => (one _ S.orthU i).trans (one _ D.orthU i).symm)
    (funext fun i => (one _ S.orthV i).trans (one _ D.orthV i).symm)

open private projection_card_mono from MatrixCompletion.CutLower in
/-- A full-rank square experiment can guarantee no more success than the
mass of its full mask, even with unrestricted randomized decoding. -/
theorem full_rank_forces_full (hn : 0 < n) {z : Scores n n} (hz : Realized n z)
    {w : Weight n n} (hw : IsLaw w) (ok : Solves n δ z w) :
    1-δ ≤ w univ := by
  by_contra! lt
  have pos : 0 < n*n := Nat.mul_pos hn hn
  have dim : n*n-1 < n*n := Nat.sub_lt pos one_pos
  obtain ⟨X,S,rfl⟩ := hz
  apply dim.not_ge
  refine projection_floor_square (n := n) (m := n) le_rfl le_rfl (sub_pos.mpr lt) ?_
  intro z G good
  let f (Ω : Sample n n) : ℝ := (G.image (sampleProj Ω)).card
  let s (Ω : Sample n n) := if Ω.card = n*n-1 then f Ω else 0
  let C := ∑ Ω, s Ω
  have snn (Ω) : 0 ≤ s Ω := ite_nonneg (Nat.cast_nonneg _) le_rfl
  have cnn : 0 ≤ C := sum_nonneg fun Ω _ => snn Ω
  have pass : InProfile n (scores S) G := by
    intro Y hY
    obtain ⟨D,_⟩ := good Y hY
    exact ⟨D,square_scores D S⟩
  have all : (univ : Sample n n).card = n*n := by simp [Entry]
  have short (Ω : Sample n n) (hΩ : Ω ≠ univ) : f Ω ≤ C := by
    have small := card_lt_card (ssubset_univ_iff.mpr hΩ)
    obtain ⟨T,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ Ω)
      (show Ω.card ≤ n*n-1 by omega) (by omega)
    calc
      f Ω ≤ f T := Nat.cast_le.mpr (projection_card_mono G sub)
      _ = s T := (if_pos sz).symm
      _ ≤ C := single_le_sum (f := s) (fun U _ => snn U) (mem_univ T)
  rw [sub_mul]
  apply sub_le_iff_le_add.mpr
  refine (ok.cut G pass).trans ?_
  calc
    _ ≤ ∑ Ω, (w Ω * C + (if Ω = univ then w Ω else 0) * G.card) := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases h : Ω = univ
      · rw [if_pos h]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hw.1 Ω)).trans
          (le_add_of_nonneg_left (mul_nonneg (hw.1 Ω) cnn))
      · rw [if_neg h, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (short Ω h) (hw.1 Ω)
    _ = C + w univ * G.card := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw.2, one_mul, sum_ite_eq', if_pos (mem_univ _)]

private theorem square_bernoulli (hn : 0 < n) (hu : δ ≤ 1)
    (p : Entry n n → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hit : 1-δ ≤ bern p univ) :
    (↑(n*n):ℝ) * (1-δ)^((↑(n*n):ℝ)⁻¹) ≤ ∑ e, p e := by
  have card : (univ : Sample n n).card = n*n := by simp [Entry]
  have count : ∑ _ : Entry n n, (1:ℝ) = (↑(n*n) : ℝ) := by
    rw [sum_const,card,nsmul_eq_mul,mul_one]
  have np : (0:ℝ) < ↑(n*n) := by positivity
  have geom := Real.geom_mean_le_arith_mean univ (fun _ => 1) p
    (fun _ _ => zero_le_one) (by rw [count]; exact np) (fun e _ => hp e)
  simp only [count,Real.rpow_one,one_mul] at geom
  have prod : 1-δ ≤ ∏ e, p e := by simpa [bern] using hit
  rw [mul_comm,← le_div_iff₀ np]
  exact (Real.rpow_le_rpow (sub_nonneg.mpr hu) prod (by positivity)).trans geom

private theorem square_realized (n : ℕ) : ∃ z : Scores n n, Realized n z := by
  let D : CompactSVD (1 : Mat n n) n :=
    ⟨1,1,fun _ => 1,by simp,by simp,fun _ => one_pos,by simp⟩
  exact ⟨scores D,_,D,rfl⟩

theorem bern_square_lower (hn : 0 < n) (hu : δ ≤ 1)
    (ok : Feasible .bernoulli n n n δ b) :
    (↑(n*n):ℝ) * (1-δ)^((↑(n*n):ℝ)⁻¹) ≤ b := by
  obtain ⟨z,hz⟩ := square_realized n
  obtain ⟨k,plan⟩ := ok
  obtain ⟨w,hw,allow,bound,solves⟩ := plan z hz
  obtain ⟨p,hp,_,rfl⟩ := independent_iff.mp allow
  rw [bern_cost] at bound
  exact (square_bernoulli hn hu p hp (full_rank_forces_full hn hz hw solves)).trans bound

/-- Independently include each entry with the Nth root of the requested
success probability. The identity kernel succeeds on the full mask. -/
theorem bor_square_upper (hn : 0 < n) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    BorFeasible n n n δ ((↑(n*n):ℝ) * (1-δ)^((↑(n*n):ℝ)⁻¹)) := by
  let p : Entry n n → ℝ := fun _ => (1-δ)^((↑(n*n):ℝ)⁻¹)
  have hp : ∀ e, 0 ≤ p e := fun _ => Real.rpow_nonneg (sub_nonneg.mpr hu) _
  have up : ∀ e, p e ≤ 1 :=
    fun _ => Real.rpow_le_one (sub_nonneg.mpr hu) (sub_le_self _ hd) (by positivity)
  have hw := bern_law p hp up
  have card : (univ : Sample n n).card = n*n := by simp [Entry]
  have all : bern p univ = 1-δ := by
    simp only [bern,p,compl_univ,card_empty,pow_zero,mul_one,prod_const,card]
    exact Real.rpow_inv_natCast_pow (sub_nonneg.mpr hu) (Nat.mul_pos hn hn).ne'
  intro z _
  refine ⟨bern p, hw, bern_independent p hp up, ?_, bor_mask hw (fun _ => copyRule n n) ?_⟩
  · rw [bern_cost]
    simp only [p,sum_const,card,nsmul_eq_mul,le_refl]
  · intro X S _
    have one := single_le_sum (f := fun Ω => bern p Ω * (copyRule n n).success Ω X)
      (fun Ω _ => mul_nonneg (hw.1 Ω) ((copyRule n n).nonneg Ω X))
      (mem_univ (univ : Sample n n))
    simpa only [all,copy_success,mul_one] using one

/-- The Borel and unrestricted independent-inclusion budgets coincide at
square full rank, including at the two endpoints of the error interval. -/
theorem bern_square_full (hn : 0 < n) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    budget .bernoulli n n n δ = (↑(n*n):ℝ) * (1-δ)^((↑(n*n):ℝ)⁻¹) ∧
    borBudget n n n δ = (↑(n*n):ℝ) * (1-δ)^((↑(n*n):ℝ)⁻¹) := by
  obtain ⟨z,hz⟩ := square_realized n
  have lower := bern_square_lower hn hu (bern_minimum hn le_rfl le_rfl hd hu).1
  have compare := bern_le_bor hn le_rfl le_rfl hd hu
  have upper := bor_le hz (bor_square_upper hn hd hu)
  exact ⟨le_antisymm (compare.trans upper) lower, le_antisymm upper (lower.trans compare)⟩

end
end MatrixCompletion.Nonadaptive
