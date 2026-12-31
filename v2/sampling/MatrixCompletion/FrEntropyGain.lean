import MatrixCompletion.FrEntropyKraft

/-! # Entropy contraction for lists satisfying upper score bounds in a single score profile -/
namespace MatrixCompletion.Nonadaptive.FrEntropy
noncomputable section
open Finset Classical Leverage Entropy
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m} {B : ℝ}

/-- Information in one random entry dominates the excess list entropy. -/
theorem information (h : Bounded r z F) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) :
    0 ≤ ∑ X ∈ F, (B*(∑ e, p.prob e * info F X e) - (Real.log F.card - overhead n r)) := by
  rcases F.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  have fp : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have hc : Coded F (fun _ => 1 / (F.card:ℝ)) (info F) := by
    refine ⟨fun _ _ => by positivity,?_,fun X hx e => ?_⟩
    · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ fp.ne']
    have pos := card_pos.mpr (show (piece F e (atEntry e X)).Nonempty
      from ⟨X,piece_mem hx _⟩)
    rw [info,neg_sub,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log fp,
      sum_const,nsmul_eq_mul]
    ring
  calc
    0 ≤ ∑ X ∈ F, (1 - (F.card:ℝ)*Real.exp (-(overhead n r) - totalInfo z (info F) X)) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      exact sub_nonneg.mpr (mul_le_of_le_one_right fp.le (FrEntropy.kraft hc h hr hn hmn (fun _ hx => info_nonneg hx)))
    _ ≤ _ := by
      refine sum_le_sum fun X hx => ?_
      have a := Real.add_one_le_exp (Real.log F.card + (-(overhead n r) - totalInfo z (info F) X))
      rw [Real.exp_add,Real.exp_log fp] at a
      linarith only [a,info_le (C:=info F) (X:=X) (info_nonneg hx) dom]

def gainBound (r : ℕ) (B : ℝ) (k : ℕ) (F : Finset (Mat n m)) :=
  Real.exp (-(overhead n r) - decay B ^ k * (Real.log F.card - overhead n r))

/-- The exponential tangent inequality applied after conditioning on the observed entry. -/
theorem gain_step (h : Bounded r z F) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    (F.card:ℝ) * gainBound r B (k+1) F ≤
    ∑ e, p.prob e * ∑ X ∈ F, gainBound r B k (piece F e (atEntry e X)) := by
  let Q := gainBound r B (k+1) F
  let D := Real.log F.card - overhead n r
  let c := decay B ^ k / B
  have cp : 0 ≤ c := div_nonneg (pow_nonneg (decay_nn hB) _) (by linarith)
  have qp : 0 ≤ Q := (Real.exp_pos _).le
  have tangent (X : Mat n m) (e : Entry n m) :
      Q + Q*c*(B*info F X e - D) ≤ gainBound r B k (piece F e (atEntry e X)) := by
    have eq : gainBound r B k (piece F e (atEntry e X)) =
        Q * Real.exp (c * (B*info F X e - D)) := by
      unfold Q gainBound c D info
      rw [← Real.exp_add,pow_succ]
      have i : B ≠ 0 := by linarith
      unfold decay
      congr 1
      field_simp
      ring
    rw [eq,mul_assoc Q c,add_comm,← mul_add_one]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) qp
  calc
    _ ≤ ∑ X ∈ F, (Q + Q*c*(B*(∑ e, p.prob e * info F X e) - D)) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg qp cp) (FrEntropy.information h hr hn hmn dom))
    _ = ∑ e, p.prob e * ∑ X ∈ F, (Q + Q*c*(B*info F X e - D)) := by
      conv_rhs =>
        enter [2,e]
        rw [mul_sum]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun X _ => ?_
      simp_rw [mul_add,mul_sub,mul_left_comm (p.prob _) (Q*c),mul_left_comm (p.prob _) (B)]
      rw [sum_add_distrib,← sum_mul,p.mass,one_mul,sum_sub_distrib,← mul_sum,← mul_sum,
        ← mul_sum,← sum_mul,p.mass,one_mul]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun X _ => tangent X e) (p.nonneg _)

open private Entropy.split Entropy.projection from MatrixCompletion.HigherEntropyBatch
/-- A lower bound on the mean number of distinct observations in a finite test. -/
theorem list_gain (h : Bounded r z F) (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    (F.card:ℝ) * gainBound r B k F ≤ ∑ x : Fin k → Entry n m,
      (∏ t, p.prob (x t)) * ((F.image (sampleProj (univ.image x))).card:ℝ) := by
  induction k generalizing F with
  | zero =>
    rcases F.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    have fp : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    rw [gainBound,pow_zero,one_mul,show -(overhead n r) - (Real.log F.card - overhead n r) =
        -Real.log F.card by ring,Real.exp_neg,Real.exp_log fp,mul_inv_cancel₀ fp.ne',
        Fintype.sum_unique,Fin.prod_univ_zero,one_mul]
    exact_mod_cast card_pos.mpr (ne.image _)
  | succ k ih =>
    let a := Fin.consEquiv (n := k) (fun _ => Entry n m)
    rw [← a.sum_comp,Fintype.sum_prod_type]
    refine (gain_step h hr hn hmn hB dom k).trans (sum_le_sum fun e _ => ?_)
    rw [Entropy.split e (gainBound r B k)]
    calc
      _ ≤ p.prob e * ∑ y ∈ F.image (atEntry e), ∑ x : Fin k → Entry n m,
          (∏ t, p.prob (x t)) * (((piece F e y).image (sampleProj (univ.image x))).card:ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (p.nonneg e)
        exact ih (fun X hx => h X (mem_filter.mp hx).1)
      _ ≤ _ := by
        rw [sum_comm,mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum,← mul_assoc,Fin.prod_univ_succ]
        simp only [a,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
        exact mul_le_mul_of_nonneg_left (Entropy.projection F e x)
          (mul_nonneg (p.nonneg e) (prod_nonneg fun _ _ => p.nonneg _))

end
end MatrixCompletion.Nonadaptive.FrEntropy
