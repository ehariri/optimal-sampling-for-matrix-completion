import MatrixCompletion.HigherEntropyCode

/-! # Entropy contraction for finite priors in a single score profile -/
namespace MatrixCompletion.Nonadaptive.Entropy
noncomputable section
open Finset Classical Leverage
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m} {B : ℝ}

theorem info_le {X : Mat n m} {C : Mat n m → Entry n m → ℝ} (hn : ∀ e, 0 ≤ C X e)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) :
    totalInfo z C X ≤ B * ∑ e, p.prob e * C X e := by
  rw [mul_sum]
  calc
    _ = ∑ e : Entry n m, (z.1 e.1 + z.2 e.2) * C X e := by
      simp only [totalInfo,rowCost,colCost,Fintype.sum_prod_type,mul_sum,add_mul,sum_add_distrib]
      congr 1
      exact sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (dom e) (hn e)

def surprise (F : Finset (Mat n m)) (w : Mat n m → ℝ) (X : Mat n m) (e : Entry n m) :=
  -Real.log (∑ Y ∈ piece F e (atEntry e X), w Y)

/-- Entropy of a finite prior with support F is bounded by the expected
entropy of a single observation, with the same additive term for every prior. -/
theorem finite_prior (h : InProfile r z F) (hr : 0 < r)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (w : Mat n m → ℝ) (hw : ∀ X ∈ F, 0 < w X) (mass : ∑ X ∈ F, w X = 1) :
    ∑ X ∈ F, w X * (-Real.log (w X)) ≤
      2*r + B * ∑ e, p.prob e * ∑ X ∈ F, w X * surprise F w X e := by
  have valid (X : Mat n m) (hx : X ∈ F) (e : Entry n m) :
      (0 < ∑ Y ∈ piece F e (atEntry e X), w Y) ∧
      (∑ Y ∈ piece F e (atEntry e X), w Y) ≤ 1 := by
    constructor
    · exact (hw X hx).trans_le (single_le_sum (fun Y hy =>
        (hw Y (mem_filter.mp hy).1).le) (piece_mem hx e))
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ F)
      (fun Y hy _ => (hw Y hy).le)).trans_eq mass
  have hc : Coded F w (surprise F w) := by
    refine ⟨fun X hx => (hw X hx).le,mass,fun X hx e => ?_⟩
    rw [surprise,neg_neg,Real.exp_log (valid X hx e).1]
  have bound : (∑ X ∈ F, w X * (-Real.log (w X) - 2*r -
      B * ∑ e, p.prob e * surprise F w X e)) ≤ 0 := by
    calc
      _ ≤ ∑ X ∈ F, (Real.exp (-(2*r) - totalInfo z (surprise F w) X) - w X) := by
        refine sum_le_sum fun X hx => ?_
        have upper := info_le (X:=X) (C:=surprise F w) (fun e => neg_nonneg.mpr
          (Real.log_nonpos (valid X hx e).1.le (valid X hx e).2)) dom
        have exp := Real.add_one_le_exp (-(2*r) - totalInfo z (surprise F w) X -
          Real.log (w X))
        rw [Real.exp_sub,Real.exp_log (hw X hx),le_div_iff₀ (hw X hx)] at exp
        linarith only [exp,mul_le_mul_of_nonneg_left upper (hw X hx).le]
      _ ≤ 0 := by rw [sum_sub_distrib,mass]; exact sub_nonpos.mpr (kraft hc h hr)
  simp only [mul_sub,sum_sub_distrib] at bound
  rw [← sum_mul,mass,one_mul] at bound
  have eq : ∑ X ∈ F, w X * (B * ∑ e, p.prob e * surprise F w X e) =
      B * ∑ e, p.prob e * ∑ X ∈ F, w X * surprise F w X e := by
    simp only [mul_sum]
    rw [sum_comm (s:=F)]
    refine sum_congr rfl fun e _ => sum_congr rfl fun X _ => ?_
    ring
  rw [eq] at bound
  linarith only [bound]

/-- Information in one random entry dominates the excess list entropy. -/
theorem information (h : InProfile r z F) (hr : 0 < r)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) :
    0 ≤ ∑ X ∈ F, (B*(∑ e, p.prob e * info F X e) - (Real.log F.card - 2*r)) := by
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
    0 ≤ ∑ X ∈ F, (1 - (F.card:ℝ)*Real.exp (-(2*r) - totalInfo z (info F) X)) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      exact sub_nonneg.mpr (mul_le_of_le_one_right fp.le (kraft hc h hr))
    _ ≤ _ := by
      refine sum_le_sum fun X hx => ?_
      have a := Real.add_one_le_exp (Real.log F.card + (-(2*r) - totalInfo z (info F) X))
      rw [Real.exp_add,Real.exp_log fp] at a
      linarith only [a,info_le (C:=info F) (X:=X) (info_nonneg hx) dom]

def decay (B : ℝ) := 1 - 1 / B
def gain (r : ℕ) (B : ℝ) (k : ℕ) (F : Finset (Mat n m)) :=
  Real.exp (-(2*r) - decay B ^ k * (Real.log F.card - 2*r))

theorem decay_nn (hB : 1 ≤ B) : 0 ≤ decay B :=
  sub_nonneg.mpr ((div_le_one (by linarith)).mpr hB)

/-- The exponential tangent inequality applied after conditioning on the observed entry. -/
theorem gain_step (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    (F.card:ℝ) * gain r B (k+1) F ≤
    ∑ e, p.prob e * ∑ X ∈ F, gain r B k (piece F e (atEntry e X)) := by
  let Q := gain r B (k+1) F
  let D := Real.log F.card - 2*r
  let c := decay B ^ k / B
  have cp : 0 ≤ c := div_nonneg (pow_nonneg (decay_nn hB) _) (by linarith)
  have qp : 0 ≤ Q := (Real.exp_pos _).le
  have tangent (X : Mat n m) (e : Entry n m) :
      Q + Q*c*(B*info F X e - D) ≤ gain r B k (piece F e (atEntry e X)) := by
    have eq : gain r B k (piece F e (atEntry e X)) =
        Q * Real.exp (c * (B*info F X e - D)) := by
      unfold Q gain c D info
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
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg qp cp) (information h hr dom))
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

end
end MatrixCompletion.Nonadaptive.Entropy
