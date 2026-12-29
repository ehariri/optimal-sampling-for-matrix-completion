import MatrixCompletion.FrEntryUpMiddle

/-! # Ordered draws in the rare-success regime -/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Real

variable {n m r k : ℕ} {α q : ℝ}

def V (n m r : ℕ) (α q : ℝ) : ℝ := B n m r α * q ^ ((1:ℝ)/((r:ℝ)*n))
def K (n m r : ℕ) (α q : ℝ) : ℝ := max ((r:ℝ)*n) (V n m r α q)
def Y (n m r : ℕ) (α q : ℝ) : ℝ :=
  (V n m r α q / ((r:ℝ)*n)) ^ (((r:ℝ)*n)/(↑(r*(n+m-r):ℕ):ℝ))
def W (n m r : ℕ) (α q : ℝ) : ℝ :=
  max (V n m r α q) (((r:ℝ)*n) * Y n m r α q)

theorem dim_range (r n m : ℕ) (hrm : r ≤ m) (hmn : m ≤ n) :
    r*n ≤ r*(n+m-r) ∧ r*(n+m-r) ≤ 2*(r*n) := by
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem exp_ten : exp 10 ≤ (2:ℝ)^20 := by
  rw [show (10:ℝ) = ((10:ℕ):ℝ)*1 by norm_num,exp_nat_mul,
    show (20:ℕ) = 2*10 from rfl,pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _

theorem exp_thirteen : exp 13 ≤ (2:ℝ)^26 := by
  rw [show (13:ℝ) = ((13:ℕ):ℝ)*1 by norm_num,exp_nat_mul,
    show (26:ℕ) = 2*13 from rfl,pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _

private theorem rare_large (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (rare : Rare n m r α) (hq : 0 < q)
    (sm : exp 10 * q ^ ((1:ℝ)/((r:ℝ)*n)) ≤ 1) :
    ∃ k : ℕ, FrIID n m r k α (2*q) ∧ (r:ℝ)*n ≤ k ∧
      16*(k:ℝ) ≤ 2^80 * K n m r α q := by
  let R := (r:ℝ)*n
  let b := B n m r α
  let κ := K n m r α q
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  have rb : R ≤ b := B_ge hrm ha
  have pb : 0 < b := pr.trans_le rb
  have rk : R ≤ κ := le_max_left _ _
  have pk : 0 < κ := pr.trans_le rk
  let L := ⌈4 * exp 10 * κ/R⌉₊
  have pos : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have lower : 4 * exp 10 * κ ≤ (L:ℝ)*R := (div_le_iff₀ pr).mp (Nat.le_ceil _)
  have upper : (L:ℝ)*R ≤ 4 * exp 10 * κ + R := by
    have size : (L:ℝ) < 4 * exp 10 * κ/R + 1 := Nat.ceil_lt_add_one (by positivity)
    have gt := mul_le_mul_of_nonneg_right size.le pr.le
    rwa [add_mul,div_mul_cancel₀ _ pr.ne',one_mul] at gt
  have need : exp 10 * q ^ ((1:ℝ)/R) ≤ min ((L:ℝ)*R/(4*b)) 1 := by
    refine le_min ((le_div_iff₀ (by positivity)).mpr ?_) sm
    have vk : b * q ^ ((1:ℝ)/R) ≤ κ := le_max_right _ _
    linarith only [lower,mul_le_mul_of_nonneg_left vk (exp_pos 10).le]
  have Rnat : r*n ≠ 0 := (Nat.mul_pos (by omega : 0 < r) (by omega : 0 < n)).ne'
  have rn : (↑(r*n):ℝ) = R := Nat.cast_mul _ _
  have power : (exp 10 * q ^ ((1:ℝ)/R)) ^ (r*n) = exp (10*R)*q := by
    rw [mul_pow,← exp_nat_mul,one_div,← rn,rpow_inv_natCast_pow hq.le Rnat,mul_comm 10]
  have success : 2*q ≤ exp (-9*R) * min ((L:ℝ)*R/(4*b)) 1 ^ (r*n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) need (r*n)) (exp_pos _).le)
    rw [power,← mul_assoc,← exp_add,show -9*R+10*R = R by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [rp,add_one_le_exp R]) hq.le
  obtain ⟨dlo,dhi⟩ := dim_range r n m hrm hmn
  have d1 : (↑(r*(n+m-r) - r*n : ℕ):ℝ) ≤ R := by
    rw [← rn]
    exact_mod_cast (show r*(n+m-r) - r*n ≤ r*n by omega)
  have d2 : R ≤ (L:ℝ)*R := le_mul_of_one_le_left pr.le (by exact_mod_cast pos)
  refine ⟨_,(rare L pos).mono success,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_mul,rn]
    exact d2.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Nat.cast_add,Nat.cast_mul,rn]
    change _ ≤ 2^80 * κ
    linarith only [upper,d1,rk,pk,mul_le_mul_of_nonneg_right exp_ten pk.le]

/-- A factor of two in success is retained for Poissonization. -/
theorem rare_iid (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (mid : Middle n m r α) (rare : Rare n m r α)
    (hq : 0 < q) (hu : q ≤ exp (-((r:ℝ)*n))) :
    ∃ k : ℕ, FrIID n m r k α (2*q) ∧ (r:ℝ)*n ≤ k ∧
      16*(k:ℝ) ≤ 2^80 * K n m r α q := by
  let R := (r:ℝ)*n
  rcases le_total (exp 10 * q ^ ((1:ℝ)/R)) 1 with sm | big
  · exact rare_large hr hrm hmn ha rare hq sm
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  obtain ⟨k,ok,ko,size,_⟩ := middle hr hrm hmn ha mid pr le_rfl
  have half : 2*q ≤ exp (-R/2) := by
    have e : 2 ≤ exp (R/2) := by linarith only [rp,add_one_le_exp (R/2)]
    have v := mul_le_mul e hu hq.le (exp_pos _).le
    rw [← exp_add,show R/2 + -((r:ℝ)*n) = -R/2 by unfold R; ring] at v
    exact v
  refine ⟨k,ok.mono half,ko,size.trans ?_⟩
  rw [P,show (r:ℝ)*n = R from rfl,div_self pr.ne',log_one,add_zero,mul_one]
  have hb := B_ge (n:=n) hrm ha
  have bp : 0 ≤ B n m r α := pr.le.trans hb
  have v : B n m r α ≤ exp 10 * V n m r α q := by
    unfold V
    change _ ≤ exp 10 * (B n m r α * q ^ ((1:ℝ)/R))
    linarith only [mul_le_mul_of_nonneg_left big bp]
  have vk : V n m r α q ≤ K n m r α q := le_max_right _ _
  have vp : 0 ≤ V n m r α q := mul_nonneg bp (by positivity)
  linarith only [v,vk,mul_le_mul_of_nonneg_right exp_ten vp]

end
end MatrixCompletion.Nonadaptive.FrUpper
