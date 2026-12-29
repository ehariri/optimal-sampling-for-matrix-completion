import MatrixCompletion.FrTreeProcess

/-! # The two descent ranges of an ordered list -/

namespace MatrixCompletion.Nonadaptive.FrUpper.Tree
noncomputable section
open Finset Classical Real

variable {ι : Type} [Fintype ι] {p : ι → ℝ}
    {D : ∀ k : ℕ, (Fin k → ι) → ℕ} {C : ℝ} {R : ℕ}

/-- The factorial ratio records successive threshold probabilities. -/
def fac (R h : ℕ) : ℝ := (h.factorial:ℝ) / (R:ℝ)^h

theorem fac_nn (R h : ℕ) : 0 ≤ fac R h := by unfold fac; positivity

private theorem fac_succ (R h : ℕ) :
    fac R (h+1) = ((h:ℝ)+1)/R * fac R h := by
  rw [fac,fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  ring

theorem fac_lower (hr : 0 < R) {h : ℕ} (le : h ≤ R) :
    exp (-(R:ℝ)) ≤ fac R h := by
  have low : exp (-(R:ℝ)) ≤ fac R R := by
    rw [exp_neg, ← one_div, fac,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    have hp : (0:ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
    exact (div_le_iff₀ hp).mp (pow_div_factorial_le_exp (R:ℝ) (by positivity) R)
  refine low.trans ?_
  have aux (j : ℕ) (hj : h ≤ j) (hj' : j ≤ R) : fac R j ≤ fac R h := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      rw [fac_succ]
      have le' : ((i:ℝ)+1)/R ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj')
      exact (mul_le_of_le_one_left (fac_nn R i) le').trans (ih (by omega))
  exact aux R le le_rfl

/-- Above R allow just one draw per threshold. -/
theorem high (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x) (hr : 0 < R)
    (drop : ∀ k x, ((D k x - R : ℕ):ℝ)^2 / (8*(R:ℝ)^2) ≤
      ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0)
    (k h : ℕ) (le : h ≤ R) :
    (fac R h)^2 * (1/8)^h * reached p D k (R+h) ≤ reached p D (k+h) R := by
  induction h generalizing k with
  | zero => simp [fac]
  | succ h ih =>
    let u := ((h:ℝ)+1)^2 / (8*(R:ℝ)^2)
    have hu' : u ≤ 1 := by
      unfold u
      rw [div_le_one (by positivity)]
      have : (h:ℝ)+1 ≤ R := by exact_mod_cast le
      nlinarith only [this,Nat.cast_nonneg (α:=ℝ) h]
    have down (x) (hx : D k x = R+h+1) :
        u ≤ ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0 := by
      refine le_trans (le_of_eq ?_) (drop k x)
      rw [hx,show R+h+1-R = h+1 by omega,Nat.cast_succ]
    have hd : u * reached p D k (R+(h+1)) ≤ reached p D (k+1) (R+h) :=
      (le_add_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr hu') (reached_nonneg hp D k (R+h)))).trans
        (step hp mass mono k (R+h) down)
    rw [show k+h.succ = k+1+h by omega]
    refine le_trans ?_ (ih (k+1) (by omega))
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (fac R h)^2 * (1/8)^h))
    rw [fac_succ,pow_succ (1/8:ℝ)]
    unfold u
    ring

/-- Below R we can wait L draws for each decrease. -/
theorem low (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x)
    (hr : 0 < R) (cap : (R:ℝ) ≤ C)
    (drop : ∀ k x, (D k x:ℝ) / C ≤
      ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0)
    (k h L : ℕ) (le : h ≤ R) :
    fac R h * (min ((L:ℝ)*R/C) 1 / 2)^h * reached p D k h ≤
      reached p D (k+L*h) 0 := by
  have rp : (0:ℝ) < R := by exact_mod_cast hr
  have cp := rp.trans_le cap
  let z := min ((L:ℝ)*R/C) 1
  have zp : 0 ≤ z := by unfold z; positivity
  induction h generalizing k with
  | zero => simp [fac]
  | succ h ih =>
    let u := ((h:ℝ)+1)/C
    have hl : (h:ℝ)+1 ≤ R := by exact_mod_cast le
    have hu : 0 ≤ u := by unfold u; positivity
    have hu' : u ≤ 1 := (div_le_one cp).mpr (hl.trans cap)
    have down (j x) (hx : D j x = h+1) :
        u ≤ ∑ i, if D (j+1) (Fin.cons i x) < D j x then p i else 0 := by
      refine le_trans (le_of_eq ?_) (drop j x)
      rw [hx,Nat.cast_succ]
    have weight : ((h:ℝ)+1)/R * (z/2) ≤ min ((L:ℝ)*u) 1 / 2 := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_min ?_ ?_
      · have cmp : z ≤ (L:ℝ)*R/C := min_le_left _ _
        refine (mul_le_mul_of_nonneg_left cmp (by positivity :
          0 ≤ ((h:ℝ)+1)/R)).trans_eq ?_
        unfold u
        field_simp
      · exact (mul_le_of_le_one_right (by positivity) (min_le_right _ _)).trans
          ((div_le_one rp).mpr hl)
    have hd := (mul_le_mul_of_nonneg_right weight (reached_nonneg hp D k (h+1))).trans
      (many_linear hp mass mono k h L hu hu' down)
    rw [show k+L*h.succ = k+L+L*h by rw [Nat.mul_succ]; omega]
    refine le_trans ?_ (ih (k+L) (by omega))
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hd (mul_nonneg (fac_nn R h) (by positivity : 0 ≤ (z/2)^h)))
    change fac R (h+1) * (z/2)^(h+1) * _ = _
    rw [fac_succ,pow_succ]
    ring

end
end MatrixCompletion.Nonadaptive.FrUpper.Tree
