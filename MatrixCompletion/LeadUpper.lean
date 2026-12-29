import MatrixCompletion.LeadBase

/-! # An upper comparison for the success probability at small budgets -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage
variable {n m r d : ℕ} {b q : ℝ}

private theorem cover_simplex (hn : 0 < n) (hm : 0 < m) (hb : 0 < b)
    (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (cost : ∑ e, p e ≤ b) :
    ∃ x : Entry n m → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = 1 ∧ ∀ e, p e ≤ b*x e := by
  let t := (b - ∑ e, p e) / ((n:ℝ)*m)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr cost) (by positivity)
  refine ⟨fun e => (p e+t)/b, fun e => div_nonneg (add_nonneg (hp e) ht) hb.le,?_,?_⟩
  · rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    unfold t
    rw [mul_div_cancel₀ _ (by positivity),add_sub_cancel,div_self hb.ne']
  · intro e
    rw [mul_div_cancel₀ _ hb.ne']
    exact le_add_of_nonneg_right ht

private theorem split_mass (d : ℕ)
    (p x : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1)
    (cost : ∑ e, p e ≤ b) (cover : ∀ e, p e ≤ b*x e)
    (G : Finset (Mat n m)) :
    (∑ A, bern p A * (G.image (sampleProj A)).card) ≤
      leadLow d G + b^d * leadTerm d x G + b^(d+1) * G.card := by
  have law := bern_law p hp hu
  have tail : chance (bern p) (fun A => d+1 ≤ A.card) ≤ b^(d+1) := by
    have one : (1:ℝ) ≤ (d+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have nn : 0 ≤ chance (bern p) (fun A => d+1 ≤ A.card) :=
      sum_nonneg fun A _ => by split; exact law.1 A; exact le_rfl
    exact (le_mul_of_one_le_right nn one).trans ((bern_factorial p hp hu _).trans
      (pow_le_pow_left₀ (sum_nonneg fun e _ => hp e) cost _))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right tail
    (Nat.cast_nonneg (α:=ℝ) G.card)))
  unfold leadLow leadTerm chance
  rw [mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  rcases lt_trichotomy A.card d with lt|eq|gt
  · simp only [if_pos lt, if_neg lt.ne, if_neg (show ¬d+1 ≤ A.card by omega),
      mul_zero,zero_mul,add_zero]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((single_le_sum (f:=bern p) (fun i _ => law.1 i) (mem_univ A)).trans law.2.le)
  · simp only [if_neg (show ¬ A.card < d by omega),if_pos eq,
      if_neg (show ¬d+1 ≤ A.card by omega),zero_mul,zero_add,add_zero,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      bern p A ≤ ∏ e ∈ A, p e := mul_le_of_le_one_right (prod_nonneg fun e _ => hp e)
        (prod_le_one (fun e _ => sub_nonneg.mpr (hu e)) (fun e _ => sub_le_self _ (hp e)))
      _ ≤ ∏ e ∈ A, (b*x e) := prod_le_prod (fun e _ => hp e) (fun e _ => cover e)
      _ = _ := by rw [prod_mul_distrib,prod_const,eq]
  · simp only [if_neg gt.not_gt,if_neg gt.ne',if_pos (show d+1 ≤ A.card by omega),
      mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (law.1 A)

/-- Every positive-budget design induces an allocation on the simplex
that passes the leading tests at tolerance b^(d+1). -/
theorem lead_upper (hn : 0 < n) (hm : 0 < m) (hb : 0 < b)
    (hq : 0 ≤ q) (feas : Feasible .bernoulli n m r (1-q) b) :
    LeadTest n m r d (b^(d+1)) (q/b^d - 2*b) := by
  intro z hz F hf
  obtain ⟨p,hp,hu,cost,pass⟩ := (bern_iff_cuts (sub_le_self _ hq)).mp feas z hz F hf
  obtain ⟨x,hx,total,cover⟩ := cover_simplex hn hm hb p hp cost
  refine ⟨x,hx,total,fun G sub low => ?_⟩
  have cut := pass G sub
  unfold ObservationCut at cut
  rw [sub_sub_cancel] at cut
  have hit := cut.trans (split_mass d p x hp hu cost cover G)
  rw [pow_succ] at hit low
  rw [sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hit,low]

end MatrixCompletion.Nonadaptive
