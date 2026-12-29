import MatrixCompletion.HigherEntryCode

/-! # Optimizing the number of live columns of the tall integer grid -/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Grid
variable {n r d h : ℕ} {L T x b δ : ℝ}

/-- Capping the square root at r keeps the record loss proportional to T.
The retained grid still has at least half the geometric mean of rn and T
positions when there are n-r free rows. -/
private theorem grid_width (hr : 2 ≤ r) (tall : 2*r ≤ n)
    (lo : (n:ℝ) ≤ T) (hi : T ≤ (r:ℝ)*n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ (loss d (n-r):ℝ) ≤ 10*T ∧
      (r:ℝ)*n*T ≤ (2*(↑(d*(n-r)):ℝ))^2 := by
  have nr : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have tp : 0 < T := by linarith only [lo,n2]
  let q := ⌈Real.sqrt T⌉₊
  let d := min r q
  have root := Real.sq_sqrt tp.le
  have one : 1 ≤ Real.sqrt T := by nlinarith only [root,Real.sqrt_nonneg T,lo,n2]
  have dp : 0 < d := lt_min (by omega)
    (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le one))
  have low : Real.sqrt T ≤ (q:ℝ) := Nat.le_ceil _
  have up : (q:ℝ) < Real.sqrt T + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg T)
  have ds : (d:ℝ)^2 ≤ 4*T := by
    have cmp : (d:ℝ) ≤ 2*Real.sqrt T := by
      have le : (d:ℝ) ≤ q := Nat.cast_le.mpr (min_le_right _ _)
      linarith only [le,up,one]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) cmp 2,root]
  have hh : ((n-r:ℕ):ℝ) ≤ T :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans lo
  have cnt : Fintype.card (Upper d) ≤ d*d := by
    simpa using Fintype.card_le_of_injective (fun a : Upper d => a.val) Subtype.val_injective
  refine ⟨d,dp,min_le_left _ _,?_,?_⟩
  · have c : (Fintype.card (Upper d):ℝ) ≤ (d:ℝ)^2 := by rw [sq]; exact_mod_cast cnt
    unfold loss
    push_cast
    linarith only [ds,hh,c]
  have side : (r:ℝ)*T ≤ (d:ℝ)^2*n := by
    rcases le_total r q with h|h
    · rw [show d = r from min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) r)]
    · rw [show d = q from min_eq_right h]
      have step : T ≤ (q:ℝ)^2 :=
        root.symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) low 2)
      exact (mul_le_mul nr step tp.le (by positivity)).trans_eq (mul_comm _ _)
  have twice : (n:ℝ) ≤ 2*↑(n-r) := by exact_mod_cast (show n ≤ 2*(n-r) by omega)
  rw [Nat.cast_mul]
  have cmp := mul_le_mul_of_nonneg_left twice (Nat.cast_nonneg (α := ℝ) d)
  linarith only [mul_le_mul_of_nonneg_right side (Nat.cast_nonneg (α := ℝ) n),
    pow_le_pow_left₀ (by positivity) cmp 2]

private theorem grid_log (tp : 0 < T) (lp : L ≤ T)
    (np : 0 < n) (rp : 0 < r)
    (le : (loss d h:ℝ) ≤ 10*T)
    (many : (r:ℝ)*n*T ≤ (2*(↑(d*h):ℝ))^2)
    (risk : Real.exp (-(11*L)) ≤ 2^(loss d h) *
      Real.exp (-((↑(d*h):ℝ) * Real.exp (-x))/2)) :
    Real.log (((r:ℝ)*n)/T) ≤ 166+2*x := by
  have lg := Real.log_le_log (Real.exp_pos _) risk
  rw [Real.log_exp,Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_exp] at lg
  have ln2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α := ℝ) (loss d h))
  have cmp : 2*(↑(d*h):ℝ) ≤ 84*Real.exp x*T := by
    have m : (↑(d*h):ℝ)*Real.exp (-x) ≤ 42*T := by
      linarith only [lg,ln2,le,lp]
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at m
    linarith only [m]
  have big : ((r:ℝ)*n)/T ≤ (84*Real.exp x)^2 := by
    apply (div_le_iff₀ tp).mpr
    apply le_of_mul_le_mul_right _ tp
    exact many.trans ((pow_le_pow_left₀ (by positivity) cmp 2).trans_eq (by ring))
  have logbig := Real.log_le_log (by positivity) big
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp] at logbig
  linarith only [logbig,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<84)]

/-- The two families supply complementary logarithms, one for the dimensions
up to the larger of n and the log-loss and one for the remaining factor. -/
theorem tall_scalar {n r : ℕ} {δ b : ℝ} (hr : 2 ≤ r) (tall : 2*r ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n)
    (nn : 0 ≤ b) (floor : (r:ℝ)*n ≤ 2^21*b)
    (first : Real.exp (-(11*(-Real.log (1-δ)))) ≤
      Real.exp (-(n:ℝ)/8*Real.exp (-(32768*b/((r:ℝ)*n)))))
    (second : ∀ d : ℕ, 0 < d → d ≤ r → Real.exp (-(11*(-Real.log (1-δ)))) ≤
      2^(loss d (n-r))*Real.exp (-((↑(d*(n-r)):ℝ) *
        Real.exp (-(32768*b/((r:ℝ)*n))))/2)) :
    higherEntryRate n r δ ≤ 2^40*b := by
  let L := -Real.log (1-δ)
  let T := max (n:ℝ) L
  let x := 32768*b/((r:ℝ)*n)
  have np : 0 < n := by omega
  have rp : 0 < r := by omega
  have lp : 0 < L := higher_loss_pos hd hu
  have lt : L ≤ T := le_max_right _ _
  have tp := lp.trans_le lt
  have xp : 0 ≤ x := by unfold x; positivity
  have one : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have high : T ≤ (r:ℝ)*n :=
    max_le (le_mul_of_one_le_left (by positivity) one) cap
  obtain ⟨d,dp,dr,le,many⟩ := grid_width hr tall (le_max_left _ _) high
  have main := grid_log (x := x) tp lt np rp le many (second d dp dr)
  have sign : Real.log (T/L) ≤ 87+x := by
    rcases le_total (n:ℝ) L with h|h
    · rw [show T = L from max_eq_right h, div_self lp.ne',Real.log_one]
      linarith only [xp]
    rw [show T = (n:ℝ) from max_eq_left h]
    exact (le_max_right _ _).trans (higher_log_estimate np lp xp first)
  have large : max 0 (Real.log ((r:ℝ)*n/L)) ≤ 253+3*x := by
    refine max_le (by linarith only [xp]) ?_
    rw [Real.log_div (by positivity) tp.ne'] at main
    rw [Real.log_div tp.ne' lp.ne'] at sign
    rw [Real.log_div (by positivity) lp.ne']
    linarith only [main,sign]
  have cost : x * ((r:ℝ)*n) = 32768*b := div_mul_cancel₀ _ (by positivity)
  change (r:ℝ)*n * (1 + max 0 (Real.log ((r:ℝ)*n/L))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left large (show 0 ≤ (r:ℝ)*n by positivity),cost,nn,floor]

end
end MatrixCompletion.Nonadaptive.Tall
