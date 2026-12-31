import MatrixCompletion.HigherEntrySigns
import MatrixCompletion.HigherEntryTransfer

/-! # Converting the entrywise obstructions to real budget bounds -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k d : ℕ} {δ b R L x : ℝ}

/-- The logarithmic factor forced by the flat-sign family. -/
def higherSignRate (n r : ℕ) (δ : ℝ) : ℝ :=
  (r:ℝ)*n * (1 + max 0 (Real.log ((n:ℝ)/(-Real.log (1-δ)))))

/-- The entrywise budget scale with the rank multiplied into the logarithm. -/
def higherEntryRate (n r : ℕ) (δ : ℝ) : ℝ :=
  (r:ℝ)*n * (1 + max 0 (Real.log (((r:ℝ)*n)/(-Real.log (1-δ)))))

theorem higher_loss_pos (hd : 0 < δ) (hu : δ < 1) : 0 < -Real.log (1-δ) :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr hu) (sub_lt_self _ hd))

theorem higher_loss_ge (hu : δ < 1) : δ ≤ -Real.log (1-δ) := by
  linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr hu)]

/-- In the range where the negative log-success does not exceed the
dimension scale, the factorial lower bound forces a linear cost. -/
theorem higher_factorial (dp : 0 < d) (nn : 0 ≤ b) (hu : δ < 1)
    (cap : -Real.log (1-δ) ≤ R) (floor : R ≤ 8*d)
    (power : (1-δ) * d.factorial ≤ b^d) : R ≤ 2^21*b := by
  have fac : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have scaled : (d:ℝ) ≤ Real.exp 9*b := by
    refine le_of_pow_le_pow_left₀ dp.ne' (by positivity) ?_
    rw [mul_pow,← Real.exp_nat_mul]
    have h := (div_le_iff₀ fac).mp (Real.pow_div_factorial_le_exp (d:ℝ) (by positivity) d)
    refine h.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left power (Real.exp_pos _).le)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ fac.le
    rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.exp_pos _) (sub_pos.mpr hu)),
      Real.log_mul (Real.exp_pos _).ne' (sub_pos.mpr hu).ne',Real.log_exp,Real.log_exp]
    linarith only [floor,cap]
  have exp_bound : Real.exp 9 ≤ (2:ℝ)^18 := by
    rw [show (9:ℝ) = ((9:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 4 by linarith only [Real.exp_one_lt_d9]) 9).trans_eq (by norm_num)
  linarith only [floor,scaled,mul_le_mul_of_nonneg_right exp_bound nn]

/-- Extract the multiplicative logarithm from an exponential miss bound. -/
theorem higher_log_estimate (hn : 0 < n) (hL : 0 < L) (hx : 0 ≤ x)
    (risk : Real.exp (-(11*L)) ≤ Real.exp (-(n:ℝ)/8*Real.exp (-x))) :
    max 0 (Real.log ((n:ℝ)/L)) ≤ 87+x := by
  have h := Real.exp_le_exp.mp risk
  have cmp : (n:ℝ) ≤ 88*L*Real.exp x := by
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h]
  refine max_le (by linarith only [hx]) ?_
  have lim : (n:ℝ)/L ≤ 88*Real.exp x := (div_le_iff₀ hL).mpr (by linarith only [cmp])
  have lg := Real.log_le_log (by positivity) lim
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at lg
  linarith only [lg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<88)]

theorem higher_sign_estimate (hn : 0 < n) (hr : 0 < r)
    (hd : 0 < δ) (hu : δ < 1) (nn : 0 ≤ b) (floor : (r:ℝ)*n ≤ 2^21*b)
    (hx : 0 ≤ x) (small : x ≤ 2^15*b/((r:ℝ)*n))
    (risk : Real.exp (-(11*(-Real.log (1-δ)))) ≤ Real.exp (-(n:ℝ)/8*Real.exp (-x))) :
    higherSignRate n r δ ≤ 2^30*b := by
  have lg := higher_log_estimate hn (higher_loss_pos hd hu) hx risk
  have cost := (le_div_iff₀ (by positivity)).mp small
  unfold higherSignRate
  linarith only [mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ (r:ℝ)*n),cost,floor,nn]

/-- In the moderate-loss range the sign logarithm alone controls the
full entry rate, since r ≤ n and the squared loss is at most n. -/
theorem higher_rate_compare (hr : 0 < r) (hrn : r ≤ n) (hd : 0 < δ) (hu : δ < 1)
    (range : (-Real.log (1-δ))^2 ≤ n ∨ (r:ℝ)*n ≤ -Real.log (1-δ)) :
    higherEntryRate n r δ ≤ 3 * higherSignRate n r δ := by
  let L := -Real.log (1-δ)
  have hl : 0 < L := higher_loss_pos hd hu
  have hn := hr.trans_le hrn
  have nn : 0 ≤ (r:ℝ)*n := by positivity
  unfold higherEntryRate higherSignRate
  rw [mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ nn
  let u := max 0 (Real.log ((n:ℝ)/L))
  have ul : 0 ≤ u := le_max_left _ _
  have ur : Real.log ((n:ℝ)/L) ≤ u := le_max_right _ _
  have lg : Real.log ((r:ℝ)*n/L) ≤ 3*u := by
    rcases range with low|high
    · have hlow : Real.log (L^2) ≤ Real.log n := Real.log_le_log (by positivity) low
      have hr' : Real.log r ≤ Real.log n :=
        Real.log_le_log (by positivity) (by exact_mod_cast hrn : (r:ℝ) ≤ n)
      rw [Real.log_pow,Nat.cast_ofNat] at hlow
      rw [Real.log_div (by positivity) hl.ne'] at ur
      rw [Real.log_div (by positivity) hl.ne',Real.log_mul (by positivity) (by positivity)]
      linarith only [hlow,hr',ur]
    · have h := Real.log_nonpos (by positivity) ((div_le_one hl).mpr high)
      linarith only [ul,h]
  change 1 + max 0 (Real.log ((r:ℝ)*n/L)) ≤ 3*(1+u)
  linarith only [max_le (show 0 ≤ 3*u by positivity) lg]

/-- At high confidence the original classification already supplies the
necessary comparison with the capped rate. -/
theorem higher_sign_dim (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    min ((n:ℝ)*m) (higherSignRate n r δ) ≤ 2*entryRate n m r δ := by
  have hn := hr.trans_le (hrm.trans hmn)
  have h1 : δ < 1 := by linarith only [hu]
  let D := ((n:ℝ)+m)/δ
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have four : 4 ≤ D := (le_div_iff₀ hd).mpr (by linarith only [two,hu])
  have one : 1 ≤ Real.log D := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) four
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
    linarith only [h,Real.log_two_gt_d9]
  have le : (n:ℝ)/(-Real.log (1-δ)) ≤ D :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (higher_loss_ge h1)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hd.le)
  have hl := higher_loss_pos hd h1
  have cmp := max_le (zero_le_one.trans one) (Real.log_le_log (by positivity) le)
  rw [entryRate,Nat.cast_mul,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
  rw [higherSignRate,dimRate,Nat.cast_mul,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [one,cmp]) (by positivity)

/-- The comparison error is absorbed by weakening the target success
from q to q^11 for δ ≥ 1/10. -/
theorem higher_absorb (hd : 1/10 ≤ δ) (hu : δ < 1)
    (hk : 1 ≤ b) (hl : -Real.log (1-δ) ≤ 8*b) :
    Real.exp (-(11*(-Real.log (1-δ)))) ≤ 1-(δ+Real.exp (-48*b)) := by
  let L := -Real.log (1-δ)
  have one : 1/10 ≤ L := hd.trans (higher_loss_ge hu)
  have half : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith only [Real.add_one_le_exp 1]
  have halfq : Real.exp (-L-1) ≤ (1-δ)*(1/2) := by
    rw [sub_eq_add_neg,Real.exp_add,show -L = Real.log (1-δ) by simp [L],
      Real.exp_log (sub_pos.mpr hu)]
    exact mul_le_mul_of_nonneg_left half (sub_pos.mpr hu).le
  have a : Real.exp (-(11*L)) ≤ Real.exp (-L-1) :=
    Real.exp_le_exp.mpr (by linarith only [one])
  have c : Real.exp (-48*b) ≤ Real.exp (-L-1) :=
    Real.exp_le_exp.mpr (by change L ≤ _ at hl; linarith only [hl,hk])
  change Real.exp (-(11*L)) ≤ _
  linarith only [a,c,halfq]

end
end MatrixCompletion.Nonadaptive
