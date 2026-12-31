import MatrixCompletion.FrRates

/-! # Inverting the simultaneous miss estimate

When the budget is below a small fraction of the ambient size, the
coupling error is smaller than the obstruction even for tiny target
failure probabilities. This avoids a separate high-confidence case.
-/
namespace MatrixCompletion.Nonadaptive.FrEntry
noncomputable section
open Real
variable {R B N x b δ : ℝ}

private theorem absorb (hr : 1 ≤ R) (hp : 0 ≤ x) (hx : x ≤ 2*R) :
    exp (-(R/4)*exp (-x)) + exp (-48*R) ≤ exp (-(R/8)*exp (-x)) := by
  let D := R/4 * exp (-x)
  have rp : 0 < R := by linarith only [hr]
  have dp : 0 ≤ D := by unfold D; positivity
  have dmax : D ≤ R :=
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith only [hp]))).trans
      (by linarith only [hr])
  have tail : exp (-48*R) ≤ exp (-D) * (D/2) := by
    have small : exp (-48*R + D + x) ≤ R/8 := by
      rw [show -48*R+D+x = -(48*R-D-x) by ring,exp_neg,← one_div]
      refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) ?_).trans
        (div_le_div_of_nonneg_right hr (by norm_num))
      linarith only [hr,hx,dmax,add_one_le_exp (48*R-D-x)]
    rw [exp_add,exp_add] at small
    calc
      _ = (exp (-48*R) * exp D * exp x) * (exp (-D) * exp (-x)) := by
        rw [exp_neg,exp_neg]
        field_simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right small (by positivity :
          0 ≤ exp (-D) * exp (-x))).trans_eq ?_
        rw [show D/2 = R/8 * exp (-x) by unfold D; ring]
        ring
  rw [show -(R/4)*exp (-x) = -D by unfold D; ring,
      show -(R/8)*exp (-x) = -D + D/2 by unfold D; ring,exp_add]
  linarith only [tail,mul_le_mul_of_nonneg_left (add_one_le_exp (D/2)) (exp_pos (-D)).le]

theorem log_low (hr : 1 ≤ R) (hp : 0 < B) (hs : N ≤ B * R)
    (hb : 0 ≤ b) (hd : 0 < δ) (hu : δ < 1)
    (regime : -log (1-δ) ≤ R)
    (seed : B * exp (log (1-δ)/R) ≤ 12*b)
    (obs : 512*b ≤ N →
      1-δ ≤ exp (-(R/4)*exp (-(1024*b/B))) + exp (-48*R)) :
    min N (B*(1+log (R/(-log (1-δ))))) ≤ b*2^30 := by
  by_cases cap : 512*b ≤ N
  case neg => exact (min_le_left _ _).trans (by linarith only [hb,not_le.mp cap])
  refine (min_le_right _ _).trans ?_
  have rp : 0 < R := by linarith only [hr]
  have base : B ≤ 36*b := by
    have le : 1/3 ≤ exp (log (1-δ)/R) := by
      refine le_trans ?_ (exp_le_exp.mpr (show -1 ≤ log (1-δ)/R from
        (le_div_iff₀ rp).mpr (by linarith only [regime])))
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (exp_pos 1) (by linarith only [exp_one_lt_d9])
    linarith only [seed,mul_le_mul_of_nonneg_left le hp.le]
  let a := -log (1-δ)
  let x := 1024*b/B
  have ap : 0 < a := neg_pos.mpr (log_neg (sub_pos.mpr hu) (sub_lt_self 1 hd))
  have xp : 0 ≤ x := by unfold x; positivity
  have xr : x ≤ 2*R := (div_le_iff₀ hp).mpr (by linarith only [cap,hs])
  have miss : R/8 * exp (-x) ≤ a := by
    have l := log_le_log (sub_pos.mpr hu) ((obs cap).trans (absorb hr xp xr))
    rw [log_exp] at l
    unfold a
    linarith only [l]
  have comp : R/a ≤ 8 * exp x := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos x)] at miss
    rw [div_le_iff₀ ap]
    linarith only [miss]
  have lg := log_le_log (div_pos rp ap) comp
  rw [log_mul (by norm_num) (exp_pos x).ne',log_exp] at lg
  have bound : log (R/a) ≤ 7+x := by
    linarith only [lg,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have eq : B*x = 1024*b := mul_div_cancel₀ _ hp.ne'
  change B*(1+log (R/a)) ≤ _
  linarith only [eq,hb,base,mul_le_mul_of_nonneg_left bound hp.le]

end
end MatrixCompletion.Nonadaptive.FrEntry

