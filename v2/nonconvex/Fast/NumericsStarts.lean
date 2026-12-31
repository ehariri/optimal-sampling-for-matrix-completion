import Fast.Numerics

/-!
# Deterministic starting-block estimates

The two branches use the same fixed number of powers. For a random
start the deterministic input is a bound on the draw and on a small
right inverse. For a recycled start it suffices to know the operator
distance to the previous estimate, its right support, and the two
bounds on the singular spectrum at an unoccupied scale.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n q r l c : ℕ} {Y P : Sq n}

private theorem decay {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hn : 1 ≤ n) (hc : n ≤ 2^c) (k : ℕ) :
    x^(k*c) ≤ 1 / (n:ℝ)^k := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ) ≤ 2^c := by exact_mod_cast hc
  apply (pow_le_pow_left₀ hx hx' _).trans
  rw [mul_comm k c, pow_mul, div_pow, one_pow, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ k)

theorem random_margin (hn : 1 ≤ n) (hc : n ≤ 2^c) :
    (1/100:ℝ) * (1/100 * 4) ^ (2*(100*c)) * ((n:ℝ)^20 * (n:ℝ)^30)
      ≤ 1 / (n:ℝ)^60 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < n := by linarith only [h₁]
  rw [← mul_assoc 2 100]
  calc
    _ ≤ (1/100:ℝ) * (1 / (n:ℝ)^200) * ((n:ℝ)^20 * (n:ℝ)^30) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (decay (by norm_num) (by norm_num) hn hc 200) (by norm_num)) (by positivity)
    _ = (1/100:ℝ) * (1 / (n:ℝ)^150) := by field_simp
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide : 60 ≤ 150)))

theorem recycled_margin (hn : 1 ≤ n) (hc : n ≤ 2^c) :
    (14/100:ℝ) * (14/100 * 4) ^ (2*(100*c)) * 1 ≤ 1 / (n:ℝ)^60 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < n := by linarith only [h₁]
  rw [mul_one, pow_mul]
  calc
    _ ≤ (14/100:ℝ) * (1 / (n:ℝ)^100) :=
      mul_le_mul_of_nonneg_left (decay (by norm_num) (by norm_num) hn hc 100) (by norm_num)
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide : 60 ≤ 100)))

namespace Plus
variable (u : Plus Y q)

/-- The block G can be the Gaussian portion of a wider starting block.
The lift through a leading space of width r is restricted to the selected
columns of width q before applying the deterministic sketch estimate. -/
theorem random_start (hn : 1 ≤ n) (hc : n ≤ 2^c)
    (b : Band Y r) (hb : ‖b.rest‖ ≤ 1/100)
    {D : Block r q} (hd : u.V = b.V.comp D) (hd' : ‖D‖ ≤ 1)
    {G : Block n r} {J : Sq r} (hg : ‖G‖ ≤ (n:ℝ)^20) (hj : ‖J‖ ≤ (n:ℝ)^30)
    (hinv : ((b.V†).comp G).comp J = ContinuousLinearMap.id ℝ (Row r))
    (hspan : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp G) = 0) :
    Nonempty (u.Start P (1 / (n:ℝ)^60)) := by
  have hlift : (G - (off b.V).comp G).comp (J.comp D) = u.V := by
    rw [split, sub_sub_cancel, comp_assoc, ← comp_assoc ((b.V†).comp G) J, hinv, id_comp, ← hd]
  have h₁ : ‖Y.comp (off b.V)‖ ≤ 1/100 := by rw [b.right_low]; exact hb
  have h₂ : ‖(Y†).comp (off b.U)‖ ≤ 1/100 := by rw [b.low_adj]; exact hb
  apply u.lifted (100*c) b.reduce b.reduce_adj h₁ h₂ (off_idem b.right) hlift hspan
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul ((left_bound b.right.compl G).trans hg)
      ((right_bound hd' J).trans hj) (norm_nonneg _) (by positivity)) (by positivity)).trans
        (random_margin hn hc)

/-- A recycled power iteration can start in any previous right support W.
No upper bound on the leading singular values is used. -/
theorem recycled_start (hn : 1 ≤ n) (hc : n ≤ 2^c)
    (hfloor : ∀ x, 15 * ‖x‖ ≤ ‖u.S x‖)
    (htail : ‖u.toBand.rest‖ ≤ 14/100)
    {W : Block n l} (hw : Ortho W)
    {X : Sq n} (hX : X.comp (off W) = 0) (hy : ‖Y-X‖ ≤ 601/100)
    (hspan : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp W) = 0) :
    Nonempty (u.Start P (1 / (n:ℝ)^60)) := by
  have hR : ‖u.R‖ ≤ 1/15 := by
    apply opNorm_le_bound _ (by norm_num)
    intro z
    have h := hfloor (u.R z)
    change 15*‖u.R z‖ ≤ ‖(u.S.comp u.R) z‖ at h
    rw [u.inv, id_apply] at h
    linarith only [h]
  have hx : (off W).comp (X†) = 0 := by
    simpa only [adjoint_comp, off_adjoint, map_zero] using
      congrArg (fun D : Sq n => D†) hX
  let G := (onto W).comp u.V
  have hnear : ‖G - u.V‖ ≤ 1/2 := by
    have h : ((off W).comp (((Y-X)†).comp u.U)).comp u.R = u.V - G := by
      rw [map_sub, sub_comp, comp_sub, ← comp_assoc (off W) (X†), hx, zero_comp,
        sub_zero, u.backward, comp_assoc, comp_assoc, u.inv, comp_id,
        off, sub_comp, id_comp]
    rw [norm_sub_rev, ← h]
    have he : ‖(off W).comp (((Y-X)†).comp u.U)‖ ≤ 601/100 :=
      (left_bound hw.compl _).trans ((right_bound u.left.norm _).trans
        ((adjoint.norm_map _).le.trans hy))
    exact (opNorm_comp_le _ _).trans ((mul_le_mul he hR (norm_nonneg _) (by norm_num)).trans
      (by norm_num))
  have hspanG : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp G) = 0 := by
    unfold G onto
    rw [comp_assoc W, ← comp_assoc (Power.sketch Y (Y†) (100*c)) W,
      ← comp_assoc (outside P), hspan, zero_comp]
  apply u.warm (100*c) htail hnear hspanG
  exact (mul_le_mul_of_nonneg_left (show 2 * ‖G-u.V‖ ≤ 1 by linarith only [hnear])
    (by positivity)).trans (recycled_margin hn hc)

end Plus

/-- The two local operator hypotheses in Run.Event imply the normalized
operator distance needed in the recycled branch. -/
theorem recycled_distance {input old M : Mat n} {a : ℝ} {X : Sq n}
    (ha : 0 < a) (hi : action input = a • Y) (ho : action old = a • X)
    (hy : op (input-M) ≤ a/100) (hx : op (old-M) ≤ 6*a) :
    ‖Y-X‖ ≤ 601/100 := by
  have he := Run.Event.spectral_triangle input M old
  simp only [op, action_sub] at he hy hx
  rw [norm_sub_rev (action M) (action old)] at he
  have hd := he.trans (add_le_add hy hx)
  rw [hi, ho, ← _root_.smul_sub a Y X, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hd
  apply le_of_mul_le_mul_left _ ha
  linarith only [hd]

end Fast.Numerics
