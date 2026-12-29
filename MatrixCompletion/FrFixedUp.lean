import MatrixCompletion.FrCross

/-! # Fixed-size achievability with strict slack, including tiny success -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real
variable {n m r : ℕ} {α δ K x y t a b : ℝ}

theorem fr_order (hmn : m ≤ n) (ha : 0 ≤ α) :
    (m:ℝ)*min (α*r) (n:ℝ) ≤ (n:ℝ)*min (α*r) (m:ℝ) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  refine le_min (mul_le_mul (by exact_mod_cast hmn) (min_le_left _ _) (by positivity)
    (Nat.cast_nonneg _)) ?_
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)

private def frDraw (r s : ℕ) (K : ℝ) := ⌈(r:ℝ)+8*K/s⌉₊

private theorem fr_draw_cost (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n)
    (hk : (r:ℝ)*n ≤ K) : (frDraw r m K:ℝ)*m ≤ 10*K := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have kp := (show (0:ℝ) ≤ (r:ℝ)*n by positivity).trans hk
  have h := Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ)+8*K/m by positivity)
  have l := mul_lt_mul_of_pos_right h mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ mp.ne'] at l
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have j := (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hmn)
    (Nat.cast_nonneg (α:=ℝ) r)).trans hk
  unfold frDraw
  linarith only [l,j,le_mul_of_one_le_left mp.le r1]

private theorem fr_draw_bound (ha : 0 < a) (r : ℕ) (K : ℝ) :
    8*(K/((m:ℝ)*a)) ≤ ((frDraw r m K:ℝ)-r)/a := by
  rw [le_div_iff₀ ha,← div_div,← mul_div_assoc,div_mul_cancel₀ _ ha.ne',← mul_div_assoc]
  exact le_sub_iff_add_le'.mpr (Nat.le_ceil _)

private theorem fr_draw_rare (ha : 0 < a) (hk : 0 ≤ K) (m r : ℕ) :
    let z := 8*(K/((m:ℝ)*a))
    z/(z+1) ≤ max 0 (1-exp (-((frDraw r m K:ℝ)-r)/a)) := by
  intro z
  have zp : 0 ≤ z := by unfold z; positivity
  refine le_trans ?_ (le_max_right _ _)
  rw [neg_div, Real.exp_neg]
  have le : z+1 ≤ exp (((frDraw r m K:ℝ)-r)/a) :=
    (add_le_add_right (fr_draw_bound (m:=m) ha r K) 1).trans (Real.add_one_le_exp _)
  refine le_trans ?_ (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) le) 1 |>.trans_eq
    (by rw [one_div]))
  field_simp
  linarith

private theorem fr_mul (ht : 0 < t) (ht' : t ≤ 1/2) (hx : t ≤ x) (hy : t ≤ y)
    (hxy : t ≤ x*y) : t ≤ 8*x/(8*x+1)*(8*y/(8*y+1)) := by
  have xp := ht.trans_le hx
  have yp := ht.trans_le hy
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg xp.le yp.le),
    mul_le_mul_of_nonneg_left hx yp.le, mul_le_mul_of_nonneg_left hy xp.le,hxy,ht]

private theorem fr_main_factor (hr : 0 < r) (ha : 0 < a) (hm : 0 < m) (hra : (r:ℝ) ≤ a)
    (hl : 0 < x) (hu : x ≤ r) (hk : (m:ℝ)*a*(1+log ((r:ℝ)/x)) ≤ K) :
    exp (-x/2) ≤ frHit r (frDraw r m K) a := by
  have lp := log_nonneg ((one_le_div hl).mpr hu)
  have h : 1+log ((r:ℝ)/x) ≤ K / ((m:ℝ)*a) := (le_div_iff₀' (by positivity)).mpr hk
  have h' : 3+max 0 (log ((r:ℝ)/x)) ≤ ((frDraw r m K:ℝ)-r)/a := by
    rw [max_eq_right lp]
    exact le_trans (by linarith only [lp,h]) (fr_draw_bound ha r K)
  apply draw_cover_size hr hra hl
  · linarith only [(le_div_iff₀ ha).mp h']


private theorem fr_using_cross (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hk : (r:ℝ)*n ≤ K)
    (ok : 1-δ ≤ frHit r (frDraw r m K) (min (α*r) (n:ℝ)) *
        frHit r (frDraw r n K) (min (α*r) (m:ℝ))) :
    FrBor .fixed n m r α (1-δ) (20 * min ((n:ℝ)*m) K) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have kp := (show (0:ℝ) < (r:ℝ)*n by positivity).trans_le hk
  have dp (s) : 0 < frDraw r s K := Nat.ceil_pos.mpr (by positivity)
  apply (fr_cross hr hrm hmn ha (dp m) (dp n) ok).increase
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 20)]
  exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num))
    (by linarith only [fr_draw_cost hr hm hmn hk,fr_draw_cost hr hn le_rfl hk])

private theorem fr_rare_cross (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hu : δ < 1) (hl : (r:ℝ) ≤ -log (1-δ)) :
    FrBor .fixed n m r α (1-δ) (20 * frSmall n m r α δ) := by
  let t := (1-δ)^((1:ℝ)/r)
  let A := (m:ℝ)*min (α*r) (n:ℝ)
  let B := (n:ℝ)*min (α*r) (m:ℝ)
  let K := frSmall n m r α δ
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have ap := zero_lt_one.trans_le ha
  have qp := sub_pos.mpr hu
  have rp : 0 < (r:ℝ) := by positivity
  have tp : 0 < t := by unfold t; positivity
  have tu : t ≤ 1/2 := by
    unfold t
    rw [Real.rpow_def_of_pos qp,← mul_div_assoc,mul_one]
    refine le_trans (b:=exp (-1)) (exp_le_exp.mpr ((div_le_iff₀ rp).mpr ?_)) ?_
    · linarith only [hl]
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have hrk : (r:ℝ)*n ≤ K := le_max_left _ _
  have kp := (show (0:ℝ) < (r:ℝ)*n by positivity).trans_le hrk
  have k1 : t*B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : sqrt (t*A*B) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hx := (le_div_iff₀ pa).mpr ((mul_le_mul_of_nonneg_left
    (fr_order (r:=r) hmn ap.le) tp.le).trans k1)
  have hy := (le_div_iff₀ pb).mpr k1
  have hxy : t ≤ K/A * (K/B) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity),← mul_assoc,← sq]
    exact (Real.sqrt_le_iff.mp k2).2
  have h := fr_mul tp tu hx hy hxy
  refine FrBor.increase (fr_using_cross hr hrm hmn ha hrk ?_)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  unfold frHit
  rw [← mul_pow,← show t^r = 1-δ from by
    unfold t; rw [one_div,Real.rpow_inv_natCast_pow qp.le hr.ne']]
  exact pow_le_pow_left₀ tp.le (h.trans (mul_le_mul
    (fr_draw_rare (by positivity) kp.le m r)
    (fr_draw_rare (by positivity) kp.le n r)
    (by dsimp [B]; positivity) (le_max_left _ _))) _

/-- A single Borel plan with a common padded size over every pair of envelopes. -/
theorem fr_fixed_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ < 1) :
    FrBor .fixed n m r α (1-δ) (20 * frFixed n m r α δ) := by
  unfold frFixed
  split
  · next h =>
    have hm := hr.trans_le hrm
    have hn := hm.trans_le hmn
    have ap := zero_lt_one.trans_le ha
    have ar : (r:ℝ) ≤ α*r := le_mul_of_one_le_left (by positivity) ha
    have lp := neg_pos.mpr (log_neg (sub_pos.mpr hu) (sub_lt_self 1 hd))
    have pos := log_nonneg ((one_le_div lp).mpr h)
    have b : (r:ℝ)*n ≤ (n:ℝ)*min (α*r) (m:ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_min ar (by exact_mod_cast hrm)) (by positivity)
    refine fr_using_cross hr hrm hmn ha (b.trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [pos]))) ?_
    have h₁ := fr_main_factor hr (by positivity) hm
      (le_min ar (by exact_mod_cast hrm.trans hmn)) lp h
      (mul_le_mul_of_nonneg_right (fr_order (r:=r) hmn ap.le) (by positivity))
    have h₂ := fr_main_factor (a:=min (α*r) (m:ℝ)) hr (by positivity) hn
      (le_min ar (by exact_mod_cast hrm)) lp h le_rfl
    refine le_trans ?_ (mul_le_mul h₁ h₂ (exp_pos _).le ((exp_pos _).le.trans h₁))
    rw [← exp_add,neg_neg,add_halves,exp_log (sub_pos.mpr hu)]
  · next h => exact fr_rare_cross hr hrm hmn ha hu (le_of_not_ge h)

end
end MatrixCompletion.Nonadaptive
