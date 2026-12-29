import MatrixCompletion.FixSizes

/-! # Choosing the block sizes and cancelling the incidence factors -/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section

variable {n m r a b c d : ℕ} {x y t k q : ℝ}

/-- The strict-slack size fits r disjoint copies and costs at most twice
the ratio of the side length to the clipped leverage bound. -/
theorem size_choice (hr : 2 ≤ r) (big : 2*(r:ℝ) < min x (n:ℝ)) :
    ∃ a : ℕ, 2 ≤ a ∧ r*a ≤ n ∧ (n:ℝ) < x*a ∧ (a:ℝ)*min x (n:ℝ) ≤ 2*n := by
  have rp : (2:ℝ) ≤ r := by exact_mod_cast hr
  have ge : 2*(r:ℝ) < n := big.trans_le (min_le_right _ _)
  have hx : 1 < x := by linarith only [rp,big.trans_le (min_le_left _ _)]
  have hn : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith only [rp,ge])
  obtain ⟨pa,_,sa⟩ := fix_support_size hn hx
  let a := max 2 (⌊(n:ℝ)/x⌋₊ + 1)
  have hp : 0 < min x (n:ℝ) := by positivity
  have bound : (a:ℝ)*min x (n:ℝ) ≤ 2*n := by
    have one : 1 ≤ (n:ℝ)/min x (n:ℝ) := (one_le_div hp).mpr (min_le_right _ _)
    have frac := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hp (min_le_left x (n:ℝ))
    have fl := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/x)
    apply (le_div_iff₀ hp).mp
    rw [show a = max 2 (⌊(n:ℝ)/x⌋₊ + 1) from rfl, Nat.cast_max,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,mul_div_assoc]
    exact max_le (by linarith only [one]) (by linarith only [one,frac,fl])
  have fit : (r:ℝ)*a ≤ n := by
    linarith only [bound, mul_le_mul_of_nonneg_left big.le (Nat.cast_nonneg a)]
  exact ⟨a,pa,by exact_mod_cast fit,sa,bound⟩

theorem root (hr : 0 < r) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (inc : q * (c:ℝ)^r ≤ x^(r*d)) :
    q^((1:ℝ)/r) * c ≤ x^d := by
  apply le_of_pow_le_pow_left₀ hr.ne' (pow_nonneg hx d)
  rw [mul_pow, ← Real.rpow_mul_natCast hq, div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0),
    Real.rpow_one,← pow_mul,Nat.mul_comm d]
  exact inc

theorem linear (hn : 0 < n) (hm : 0 < m) (pa : 2 ≤ a) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (by' : (b:ℝ)*y ≤ 2*m)
    (inc : t*a ≤ k*(6*a/n)*(6*b/m)) :
    t*((n:ℝ)*y) ≤ 256*k := by
  have ha : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < a*m by positivity)
  calc
    _ = t*a*((n:ℝ)*m*y) := by ring
    _ ≤ k*(6*a/n)*(6*b/m)*((n:ℝ)*m*y) :=
      mul_le_mul_of_nonneg_right inc (by positivity)
    _ = (36*k*a)*(b*y) := by field_simp; ring
    _ ≤ (36*k*a)*(2*m) := mul_le_mul_of_nonneg_left by' (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ k*a*m by positivity]

theorem quadratic (hn : 0 < n) (hm : 0 < m) (pa : 2 ≤ a) (pb : 2 ≤ b)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ax : (a:ℝ)*x ≤ 2*n) (by' : (b:ℝ)*y ≤ 2*m)
    (inc : t*(((a-1)*(b-1) : ℕ):ℝ) ≤ (k*(6*a/n)*(6*b/m))^2) :
    Real.sqrt (t*((m:ℝ)*x)*((n:ℝ)*y)) ≤ 256*k := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast pa
  have hb : (2:ℝ) ≤ b := by exact_mod_cast pb
  have low : (a:ℝ)*b ≤ 4*((a:ℝ)-1)*((b:ℝ)-1) := by
    nlinarith only [ha,hb]
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ a by omega),
    Nat.cast_sub (show 1 ≤ b by omega),Nat.cast_one] at inc
  have step : t*(a*b) ≤ 4*(k*(6*a/n)*(6*b/m))^2 := by
    linarith only [inc, mul_le_mul_of_nonneg_left low ht]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)*b*n*m by positivity)
  calc
    _ = t*(a*b)*(((n:ℝ)*m)^2*x*y) := by ring
    _ ≤ 4*(k*(6*a/n)*(6*b/m))^2 * (((n:ℝ)*m)^2*x*y) :=
      mul_le_mul_of_nonneg_right step (by positivity)
    _ = (5184*k^2*a*b)*(a*x)*(b*y) := by field_simp; ring
    _ ≤ (5184*k^2*a*b)*(2*n)*(2*m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ax (by positivity)) by' (by positivity)
        (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ k^2*(a:ℝ)*b*n*m by positivity]

end
end MatrixCompletion.Nonadaptive.FrBlock
