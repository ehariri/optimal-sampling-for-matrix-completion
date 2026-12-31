import MatrixCompletion.FixCross

/-! # Draw counts for a fixed-size rank-one cross

A draw costs the length of the selected line. The two directions can have
different prices and different minimum hit probabilities.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m s t : ℕ} {α δ : ℝ}

/-- The fixed-size rate at positive success at most 9/10 and strict slack. -/
def fixRate (n m : ℕ) (α δ : ℝ) : ℝ :=
  let A := (m:ℝ) * min α (n:ℝ)
  let B := (n:ℝ) * min α (m:ℝ)
  max (n:ℝ) (max ((1-δ)*B) (Real.sqrt ((1-δ)*A*B)))

private theorem chord_hit {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (19/20)*x ≤ 1 - Real.exp (x*(-4)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-4:ℝ)) (Set.mem_univ (0:ℝ))
    hx (sub_nonneg.mpr hu) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have small : Real.exp (-4) ≤ 1/20 := by
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    calc
      (20:ℝ) ≤ (5/2:ℝ)^4 := by norm_num
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith only [h,mul_le_mul_of_nonneg_left small hx]

private theorem line_hit {β K d : ℝ} (hβ : 1 ≤ β) (hd : 0 < d)
    (hk : 0 ≤ K) (hc : 8*K/d ≤ (s:ℝ)) :
    19/20 * min 1 (2*K/(d*β)) ≤ 1-(1-1/β)^s := by
  have bp := zero_lt_one.trans_le hβ
  let x := min 1 (2*K/(d*β))
  apply (chord_hit (x:=x) (by unfold x; positivity) (min_le_left _ _)).trans
  apply sub_le_sub_left
  calc
    _ ≤ Real.exp (-(1/β))^s :=
      pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one bp).mpr hβ))
        (by linarith only [Real.add_one_le_exp (-(1/β))]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      have xp : x * (d*β) ≤ 2*K := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      apply le_of_mul_le_mul_right _ (show 0 < d*β by positivity)
      rw [show (s:ℝ) * -(1/β)*(d*β) = -(s:ℝ)*d by field_simp]
      linarith only [xp,(div_le_iff₀ hd).mp hc]

private theorem two_hits {A B K q : ℝ} (ap : 0 < A) (ab : A ≤ B) (kp : 0 ≤ K)
    (hu : q ≤ 9/10) (hb : q*B ≤ K) (hc : q*A*B ≤ K^2) :
    q ≤ (19/20 * min 1 (2*K/A)) * (19/20 * min 1 (2*K/B)) := by
  have bp := ap.trans_le ab
  have ba := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*K) ap ab
  rcases le_total 1 (2*K/B) with h|h
  · rw [min_eq_left h, min_eq_left (h.trans ba)]
    linarith only [hu]
  rw [min_eq_right h]
  rcases le_total 1 (2*K/A) with g|g
  · rw [min_eq_left g]
    have := (le_div_iff₀ bp).mpr hb
    rw [mul_div_assoc]
    linarith only [this,div_nonneg kp bp.le]
  rw [min_eq_right g]
  apply le_of_mul_le_mul_right _ (show 0 < A*B by positivity)
  rw [show (19/20*(2*K/A))*(19/20*(2*K/B))*(A*B) = (361/100)*K^2 by
    field_simp; ring]
  linarith only [hc,sq_nonneg K]

/-- Two independently drawn lines already suffice at very small success. -/
theorem fix_one_cross (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hq : 1-δ ≤ 1 / (min α (n:ℝ)*min α (m:ℝ))) :
    EnvelopeFeasible .fixed n m 1 α δ (↑(n+m-1:ℕ)) := by
  apply fix_cross hm hmn ha (s:=1) (t:=1) one_pos one_pos
  · simp [add_comm]
  · have h := Nat.mul_le_mul_right (m-1) (show 1 ≤ n from hm.trans_le hmn)
    rw [one_mul, Nat.mul_sub_left_distrib, mul_one] at h
    have hnm := Nat.mul_le_mul_left n (show 1 ≤ m from hm)
    rw [mul_one] at hnm
    omega
  · simpa [one_div,mul_inv,mul_comm] using hq

/-- Choosing a separate draw count on each side costs at most 18 times
the maximum of the three necessary scales. -/
theorem fix_low_upper (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 1/10 ≤ δ) :
    ∃ b, EnvelopeFeasible .fixed n m 1 α δ b ∧ b ≤ 18 * fixRate n m α δ := by
  let A := (m:ℝ) * min α (n:ℝ)
  let B := (n:ℝ) * min α (m:ℝ)
  let K := fixRate n m α δ
  have hn := hm.trans_le hmn
  have ap := zero_lt_one.trans_le ha
  have pa : 0 < A := by unfold A; positivity
  have ab : A ≤ B := by
    unfold A B
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) ap.le) (mul_comm _ _).le
  have kn : (n:ℝ) ≤ K := le_max_left _ _
  have kp : 0 < K := lt_of_lt_of_le (by positivity) kn
  have kb : (1-δ)*B ≤ K := le_max_of_le_right (le_max_left _ _)
  have kc : (1-δ)*A*B ≤ K^2 := (Real.sqrt_le_iff.mp
    (show Real.sqrt ((1-δ)*A*B) ≤ K from le_max_of_le_right (le_max_right _ _))).2
  let s := ⌈8*K/m⌉₊
  let t := ⌈8*K/n⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  refine ⟨_,fix_cross hm hmn ha hs ht le_rfl (min_le_left _ _) ?_,?_⟩
  · have u := line_hit (s:=s) (le_min ha (by exact_mod_cast hn : (1:ℝ) ≤ n))
      (show 0 < (m:ℝ) by positivity) kp.le (Nat.le_ceil _)
    have v := line_hit (s:=t) (le_min ha (by exact_mod_cast hm : (1:ℝ) ≤ m))
      (show 0 < (n:ℝ) by positivity) kp.le (Nat.le_ceil _)
    exact (two_hits pa ab kp.le (by linarith only [hd]) kb kc).trans
      (mul_le_mul u v (by positivity) (le_trans (by positivity) u))
  · have price {d : ℕ} (h : 0 < d) : (⌈8*K/d⌉₊:ℝ)*d ≤ 8*K+d := by
      have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
        (by positivity : (0:ℝ) ≤ 8*K/d)).le (Nat.cast_nonneg (α:=ℝ) d)
      rwa [add_mul,one_mul,div_mul_cancel₀ _ (by positivity)] at he
    apply le_trans (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _)))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    change (⌈8*K/m⌉₊:ℝ)*m + (⌈8*K/n⌉₊:ℝ)*n ≤ 18*K
    linarith only [price hm, price hn, kn, show (m:ℝ) ≤ n by exact_mod_cast hmn]

end
end MatrixCompletion.Nonadaptive
