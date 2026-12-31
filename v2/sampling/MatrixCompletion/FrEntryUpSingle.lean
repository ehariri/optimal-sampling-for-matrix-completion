import MatrixCompletion.FrEntryUpRare

/-! # Retaining a single count for very small inclusion budgets -/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Real Sampling

variable {n m r k d : ℕ} {α q y : ℝ}

private theorem poisson_mass (hd : 0 < d) (hy : 0 ≤ y) (h : exp 13 * y ≤ 1) :
    exp (12*(d:ℝ)) * y^d ≤ pois (exp 13 * y * d) d := by
  have dd : 0 < (d:ℝ) := by positivity
  have cnt : exp 13 * y * d ≤ (d:ℝ) := mul_le_of_le_one_left dd.le h
  have fac : (d.factorial:ℝ) ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  have mass : (exp 13*y)^d ≤ (exp 13*y*d)^d / d.factorial := by
    rw [mul_pow (exp 13*y), le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left fac (by positivity)
  have bound := mul_le_mul (exp_le_exp.mpr (neg_le_neg cnt)) mass (by positivity) (exp_pos _).le
  rw [mul_pow,← exp_nat_mul,← mul_assoc,← exp_add,show -(d:ℝ)+d*13 = 12*d by ring] at bound
  exact bound

private theorem exact_power (hr : 0 < r) (hn : 0 < n) (hd : 0 < d)
    (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    ((b*q^((1:ℝ)/((r:ℝ)*n))/((r:ℝ)*n)) ^ (((r:ℝ)*n)/(d:ℝ))) ^ d *
        (((r:ℝ)*n)/(4*b)) ^ (r*n) = q/4^(r*n) := by
  have rp : 0 < (r:ℝ)*n := by positivity
  have Rn : r*n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hr hn)
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
    ← Nat.cast_mul,Real.rpow_natCast,← mul_pow]
  have eq : b*q^((1:ℝ)/((↑(r*n)):ℝ))/((↑(r*n)):ℝ) *
      (((↑(r*n)):ℝ)/(4*b)) = q^((1:ℝ)/((↑(r*n)):ℝ))/4 := by field_simp
  rw [eq,div_pow,one_div,Real.rpow_inv_natCast_pow hq.le Rn]

private theorem exp_cost (le : r*n ≤ d) :
    (4:ℝ)^(r*n) ≤ exp (12*(d:ℝ)) * exp (-9*((r:ℝ)*n)) := by
  have step : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp 3]
  refine (pow_le_pow_left₀ (by norm_num) step _).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp,← Nat.cast_mul]
  linarith only [show (↑(r*n):ℝ) ≤ d by exact_mod_cast le]

/-- The block estimate at L = 1 requests exactly the chart dimension.
One Poisson term therefore gives the fractional-power inclusion rate. -/
theorem single (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (rare : Rare n m r α) (hq : 0 < q) (small : exp 13 * Y n m r α q ≤ 1) :
    FrBor .bernoulli n m r α q (2^110 * W n m r α q) := by
  let R := (r:ℝ)*n
  let b := B n m r α
  let d := r*(n+m-r)
  let y := Y n m r α q
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  have rb : R ≤ b := B_ge hrm ha
  have pb : 0 < b := pr.trans_le rb
  have vp : 0 < V n m r α q := mul_pos pb (by positivity)
  have py : 0 < y := Real.rpow_pos_of_pos (div_pos vp pr) _
  obtain ⟨dlo,dhi⟩ := dim_range r n m hrm hmn
  have rh : 0 < r := by omega
  have hn : 0 < n := by omega
  have dp : 0 < d := (Nat.mul_pos rh hn).trans_le dlo
  have mt : R/(4*b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ok := rare 1 (by decide)
  rw [one_mul,Nat.sub_add_cancel dlo,Nat.cast_one,one_mul,min_eq_left mt] at ok
  have eq : y ^ d * (R/(4*b))^(r*n) = q/4^(r*n) := exact_power rh hn dp hq pb
  have expb : (4:ℝ)^(r*n) ≤ exp (12*(d:ℝ)) * exp (-9*R) := exp_cost dlo
  have lower : q ≤ pois (exp 13 * y * d) d * (exp (-9*R) * (R/(4*b)) ^ (r*n)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (poisson_mass dp py.le small) (by positivity))
    rw [mul_mul_mul_comm,eq]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity),mul_comm q]
    exact mul_le_mul_of_nonneg_right expb hq.le
  refine (ok.single (by positivity) lower).increase ?_
  have dr : (d:ℝ) ≤ 2*R := by
    unfold R
    exact_mod_cast dhi
  have hi : R*y ≤ W n m r α q := le_max_right _ _
  have dv : (d:ℝ)*y ≤ 2*R*y := mul_le_mul_of_nonneg_right dr py.le
  linarith only [hi,dv,mul_le_mul_of_nonneg_right exp_thirteen
    (by positivity : 0 ≤ (d:ℝ)*y),mul_pos pr py]

/-- For larger budgets we keep all records of sufficient length.
In the complementary case a single Poisson term saves a factor y. -/
theorem rare_bern (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (rare : Rare n m r α) (hq : 0 < q)
    (ok : FrIID n m r k α (2*q)) (ko : (r:ℝ)*n ≤ k)
    (size : 16*(k:ℝ) ≤ 2^80 * K n m r α q) :
    FrBor .bernoulli n m r α q (2^110 * W n m r α q) := by
  let R := (r:ℝ)*n
  let y := Y n m r α q
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  rcases le_total (exp 13*y) 1 with small | big
  · exact single hr hrm hmn ha rare hq small
  have yy : 0 ≤ y := nonneg_of_mul_nonneg_right (zero_le_one.trans big) (exp_pos _)
  have cmp : 1 ≤ (2:ℝ)^26 * y := big.trans (mul_le_mul_of_nonneg_right exp_thirteen yy)
  have hi : R*y ≤ W n m r α q := le_max_right _ _
  have kl : K n m r α q ≤ 2^26 * W n m r α q := by
    have bound : R ≤ 2^26 * W n m r α q := by
      linarith only [mul_le_mul_of_nonneg_left cmp pr.le,hi]
    refine max_le bound ((le_max_left _ (R*y)).trans ?_)
    exact le_mul_of_one_le_left ((mul_nonneg pr.le yy).trans hi) (by norm_num)
  have pos : 0 ≤ K n m r α q := pr.le.trans (le_max_left _ _)
  have tail : exp (-9*(k:ℝ)) ≤ 1/2 := by
    rw [neg_mul,exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    change R ≤ _ at ko
    linarith only [ko,rp,add_one_le_exp (9*(k:ℝ))]
  exact (ok.bernoulli (by positivity)
    (show q ≤ (1-exp (-9*(k:ℝ)))*(2*q) by
      linarith only [mul_le_mul_of_nonneg_right tail hq.le])).increase
        (by linarith only [kl,size,pos])

end
end MatrixCompletion.Nonadaptive.FrUpper
