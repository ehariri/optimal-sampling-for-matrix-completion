import MatrixCompletion.NAModel

/-! # Confidence and count bounds for disjoint missed rectangles -/

namespace MatrixCompletion.Nonadaptive

private theorem floor_log {z : ℝ} (hz : 0 ≤ z) (hh : z ≤ 1/2) :
    -(2*z) ≤ Real.log (1-z) := by
  have hp : 0 < 1-z := by linarith
  have inv : (1-z)⁻¹ ≤ 1+2*z := (inv_le_iff_one_le_mul₀ hp).mpr
    (by nlinarith only [mul_nonneg hz (show 0 ≤ 1-2*z by linarith only [hh])])
  linarith only [inv, Real.one_sub_inv_le_log_of_pos hp]

private theorem confidence_scale {D K x δ : ℝ}
    (hD : 0 < D) (hmany : D ≤ 8*K) (hK : 1 ≤ K)
    (hd : 0 < δ) (hd1 : δ ≤ 1/10) (hx : 4096*x ≤ Real.log (D/δ)) :
    8*δ ≤ K * Real.exp (-x) := by
  have hp : 0 < K := by linarith
  have dlog := Real.log_le_log hD hmany
  rw [Real.log_mul (by norm_num) hp.ne'] at dlog
  rw [Real.log_div hD.ne' hd.ne'] at hx
  have a := Real.log_le_sub_one_of_pos (show 0 < 8*δ by positivity)
  rw [Real.log_mul (by norm_num) hd.ne'] at a
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) hd.ne', Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [a, Real.log_nonneg hK, hx, hd1, dlog,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

private theorem transfer_scale {n m r K b x : ℝ}
    (hr : 2 ≤ r) (hmn : m ≤ n) (hn : 0 < n) (hK : 1 ≤ K)
    (hb : 1 ≤ b) (limit : 1048576*b ≤ n*m) (hx : x = 256*b/(r*n)) :
    8*Real.exp (-(3*b)) ≤ K*Real.exp (-x) ∧ 8*Real.exp (-(3*b)) ≤ 1 := by
  have hn' : 1024 ≤ n := by nlinarith only [limit,hb,hn,mul_le_mul_of_nonneg_left hmn hn.le]
  have rn : 2048 ≤ r*n := by nlinarith only [mul_le_mul_of_nonneg_right hr hn.le,hn']
  have tx : x ≤ b/8 := by
    rw [hx, div_le_iff₀ (by linarith : 0 < r*n)]
    nlinarith only [mul_le_mul_of_nonneg_left rn (show 0 ≤ b by linarith)]
  have lg : Real.log 8 < (21:ℝ)/10 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h : 8*Real.exp (-(3*b)) ≤ Real.exp (-(b/8)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    linarith
  exact ⟨h.trans ((Real.exp_le_exp.mpr (neg_le_neg tx)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hK)),
    h.trans (Real.exp_le_one_iff.mpr (by linarith))⟩

/-- The expected miss count covers both the desired confidence and the
cost of comparing the successive design to independent inclusions. -/
theorem independent_scale {n m r K : ℕ} {δ b : ℝ}
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (many : n ≤ 4*K)
    (hd : 0 < δ) (hd1 : δ ≤ 1/10) (hb : 0 ≤ b)
    (small : 2^20 * b ≤ entryRate n m r δ) :
    let a := (K:ℝ) * (1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/r⌉₊
    8*δ ≤ a ∧ (1 ≤ b → 8*Real.exp (-(3*b)) ≤ a ∧ 8*Real.exp (-(3*b)) ≤ 1) := by
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have kp : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  obtain ⟨cap,rate⟩ := le_min_iff.mp small
  unfold dimRate at rate
  rw [Nat.cast_mul] at cap rate
  norm_num at cap rate
  let z := 64*b/((n:ℝ)*m)
  let x := 256*b/((r:ℝ)*n)
  let w := ⌈(m:ℝ)/r⌉₊
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : z ≤ 1/2 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith only [cap,hb]
  have hw : (w:ℝ) ≤ 2*((m:ℝ)/r) := by
    have h : (1:ℝ) ≤ (m:ℝ)/r := (one_le_div rp).mpr (by exact_mod_cast hrm)
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)).le.trans (by linarith only [h])
  have exp_le : Real.exp (-x) ≤ (1-z)^w := by
    have h : 0 < 1-z := by linarith only [hh]
    rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos h _), Real.log_exp, Real.log_pow]
    have tx : 2*((m:ℝ)/r)*(2*z) = x := by unfold z x; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left (floor_log hz hh) (Nat.cast_nonneg w),
      mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2*z),tx]
  have growth : 4096*x ≤ Real.log (((n:ℝ)+m)/δ) := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [rate]
  have bound := mul_le_mul_of_nonneg_left exp_le (Nat.cast_nonneg K)
  constructor
  · exact (confidence_scale (by positivity)
      (by exact_mod_cast (show n+m ≤ 8*K by omega)) kp hd hd1 growth).trans bound
  intro one
  obtain ⟨ht,ho⟩ := transfer_scale (by exact_mod_cast hr : (2:ℝ) ≤ r)
    (by exact_mod_cast hmn : (m:ℝ) ≤ n) np kp one cap (show x = _ from rfl)
  exact ⟨ht.trans bound,ho⟩

end MatrixCompletion.Nonadaptive
