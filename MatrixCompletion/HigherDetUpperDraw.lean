import MatrixCompletion.HigherDetTwo
import MatrixCompletion.DeltaList

/-! # A small set hitting every rectangle from two finite families -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m p k : ℕ}

theorem finite_hit (X : Finset (Finset (Fin n))) (Y : Finset (Finset (Fin m)))
    (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 1) (sv : ∑ j, v j = 1)
    {a b t : ℝ} (cx : (X.card:ℝ) ≤ Real.exp a) (cy : (Y.card:ℝ) ≤ Real.exp b)
    (mass : ∀ A ∈ X, ∀ B ∈ Y, t ≤ (∑ i ∈ A, u i) * (∑ j ∈ B, v j))
    (cost : a+b < k*t) :
    ∃ H : Sample n m, H.card ≤ k ∧ ∀ A ∈ X, ∀ B ∈ Y, ¬ Disjoint H (A ×ˢ B) := by
  let q (e : Entry n m) := u e.1 * v e.2
  have nn (e) : 0 ≤ q e := mul_nonneg (hu _) (hv _)
  have sq : ∑ e, q e = 1 := by
    unfold Entry q
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,sv,mul_one,su]
  let w (x : Fin k → Entry n m) := ∏ i, q (x i)
  let miss (z : Finset (Fin n) × Finset (Fin m)) (x : Fin k → Entry n m) :=
    if Disjoint (univ.image x) (z.1 ×ˢ z.2) then w x else 0
  let F := X ×ˢ Y
  have low (z) (hz : z ∈ F) : (∑ x, miss z x) ≤ Real.exp (-(k:ℝ)*t) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have step : t ≤ ∑ e ∈ z.1 ×ˢ z.2, q e := by
      rw [sum_product]
      simp only [q,← mul_sum,← sum_mul]
      exact mass _ h1 _ h2
    have tot : ∑ e ∈ z.1 ×ˢ z.2, q e ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => nn e)).trans_eq sq
    unfold miss w
    rw [iid_miss k q sq,neg_mul,← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr tot)
      (by linarith only [step,Real.add_one_le_exp (-t)]) _
  by_contra! fail
  have lower : 1 ≤ ∑ x, ∑ z ∈ F, miss z x := by
    rw [← iid_total k q sq]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨A,hA,B,hB,h⟩ := fail (univ.image x) (by simpa using
      (card_image_le (f := x) (s := univ)))
    have pos (z) (_ : z ∈ F) : 0 ≤ miss z x := by
      unfold miss w
      split
      · exact prod_nonneg (fun i _ => nn _)
      · exact le_rfl
    have bound := single_le_sum (f := fun z => miss z x) pos (show (A,B) ∈ F from mem_product.mpr ⟨hA,hB⟩)
    simpa only [miss,if_pos h,w] using bound
  rw [sum_comm] at lower
  have less : (∑ z ∈ F, ∑ x, miss z x) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum low) ?_
    rw [sum_const,nsmul_eq_mul,show F.card = X.card*Y.card from card_product X Y,
      Nat.cast_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul cx cy (by positivity) (by positivity)) (by positivity)) ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
    linarith only [cost]
  exact lower.not_gt less

def logFactor (n p : ℕ) := 1 + max 0 (Real.log ((n:ℝ)/p))

theorem binomial_bound (hn : 0 < n) (hp : 0 < p) :
    (n.choose p:ℝ) ≤ Real.exp (p * logFactor n p) := by
  have ratio := Real.pow_div_factorial_le_exp (p:ℝ) (Nat.cast_nonneg (α := ℝ) p) p
  have pp : (0:ℝ) < p := by positivity
  calc
    _ ≤ (n:ℝ)^p / p.factorial := Nat.choose_le_pow_div _ _
    _ = ((p:ℝ)^p / p.factorial) * ((n:ℝ)/p)^p := by rw [div_pow]; field_simp
    _ ≤ Real.exp (p:ℝ) * ((n:ℝ)/p)^p := mul_le_mul_of_nonneg_right ratio (by positivity)
    _ = Real.exp ((p:ℝ) + (p:ℝ)*Real.log ((n:ℝ)/p)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
    _ ≤ _ := by
      rw [Real.exp_le_exp,logFactor,mul_add,mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) pp.le)

end
end MatrixCompletion.Nonadaptive.HigherDet
