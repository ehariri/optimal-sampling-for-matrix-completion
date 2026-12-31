import Fast.GevreyFilter

/-!
# The regularized scalar multiplier of the small core

Clipping the reciprocal argument and then the square-root argument gives
an identical formula with nonsingular intermediate operations. It also
gives a global Lipschitz extension with the same values on [0,1].
-/

noncomputable section
namespace Fast.Gevrey

def coreScale (z : ℝ) := (max z (1/5))⁻¹
def coreArg (z : ℝ) := Real.sqrt (max (coreScale z - 1) 1) - 1
def core (z : ℝ) := (1 - ψ (coreArg z)) * coreScale z

theorem coreScale_bounds (z : ℝ) : 0 < coreScale z ∧ coreScale z ≤ 5 := by
  have hh : (1 : ℝ)/5 ≤ max z (1/5) := le_max_right _ _
  have hp : 0 < max z (1/5) := by linarith
  exact ⟨inv_pos.mpr hp, (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)⟩

theorem coreScale_lip (x y : ℝ) : |coreScale x - coreScale y| ≤ 25 * |x-y| := by
  have hx := coreScale_bounds x
  have hy := coreScale_bounds y
  have ha : 0 < max x (1/5) := inv_pos.mp hx.1
  have hb : 0 < max y (1/5) := inv_pos.mp hy.1
  unfold coreScale at hx hy ⊢
  rw [inv_sub_inv' ha.ne' hb.ne', abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos hy.1,
    abs_sub_comm (max y _) (max x _)]
  refine (mul_le_mul (mul_le_mul hx.2 (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _)
    (by norm_num)) hy.2 hy.1.le (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem sqrt_lip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x-y| := by
  have h : 1 ≤ |Real.sqrt x + Real.sqrt y| :=
    (le_add_of_le_of_nonneg (Real.one_le_sqrt.mpr hx) (Real.sqrt_nonneg _)).trans
      (le_abs_self _)
  apply (le_mul_of_one_le_right (abs_nonneg _) h).trans
  rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt (zero_le_one.trans hx),
    Real.sq_sqrt (zero_le_one.trans hy)]

theorem coreArg_lip (x y : ℝ) : |coreArg x - coreArg y| ≤ 25 * |x-y| := by
  unfold coreArg
  rw [sub_sub_sub_cancel_right]
  refine (sqrt_lip (le_max_right _ _) (le_max_right _ _)).trans
    ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  exact coreScale_lip _ _

theorem psi_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |ψ x - ψ y| ≤ C * |x-y| := by
  obtain ⟨hc,A,_,h⟩ := controlled_psi
  have hd := hc.differentiable (nat_le_infty 1)
  have hb (x) : ‖deriv ψ x‖ ≤ A^2 := by simpa using h x 1
  refine ⟨A^2, sq_nonneg _, ?_⟩
  intro x y
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)

theorem core_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |core x - core y| ≤ C * |x-y| := by
  obtain ⟨C,hc,h⟩ := psi_lipschitz
  refine ⟨25 + 125*C, by positivity, ?_⟩
  intro x y
  have hψ := (h (coreArg y) (coreArg x)).trans
    (mul_le_mul_of_nonneg_left (coreArg_lip y x) hc)
  rw [abs_sub_comm y x] at hψ
  have h₁ : |1 - ψ (coreArg x)| ≤ 1 := by
    obtain ⟨hl,hu⟩ := psi_unit (coreArg x)
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ hl
  rw [show core x - core y = (1 - ψ (coreArg x)) * (coreScale x - coreScale y)
      + (ψ (coreArg y) - ψ (coreArg x)) * coreScale y by unfold core; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (coreScale_bounds y).1]
  refine (add_le_add (mul_le_mul h₁ (coreScale_lip x y) (abs_nonneg _) zero_le_one)
    (mul_le_mul hψ (coreScale_bounds y).2 (coreScale_bounds y).1.le (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem core_zero {z : ℝ} (hz : z ≤ 1/5) : core z = 0 := by
  have he : coreArg z = 1 := by
    unfold coreArg coreScale
    rw [max_eq_right hz]
    norm_num
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [core, he, psi_one le_rfl, sub_self, zero_mul]

theorem core_formula {z : ℝ} (hz : 0 < z) :
    core z = (1 - ψ (Real.sqrt (1/z - 1) - 1)) / z := by
  by_cases ht : z ≤ 1/5
  · have hs : 5 ≤ z⁻¹ := by rw [← one_div, le_div_iff₀ hz]; linarith
    have hs' : 2 ≤ Real.sqrt (1/z - 1) := by
      rw [one_div, Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    rw [core_zero ht, psi_one (by linarith : 1 ≤ Real.sqrt (1/z-1) - 1), sub_self, zero_div]
  · have he : coreScale z = z⁻¹ := by rw [coreScale, max_eq_left (le_of_not_ge ht)]
    rw [core, coreArg, he, one_div, div_eq_mul_inv]
    rcases le_total (z⁻¹ - 1) 1 with h | h
    · rw [max_eq_right h, Real.sqrt_one, sub_self, psi_zero le_rfl,
        psi_zero (sub_nonpos.mpr (Real.sqrt_le_one.mpr h))]
    · rw [max_eq_left h]

/-- The damped core identity is exact even at zero singular values. -/
theorem core_identity {s : ℝ} (hs : 0 ≤ s) :
    s - s * (1+s^2)⁻¹ * core ((1+s^2)⁻¹) = f s := by
  rw [core_formula (by positivity), one_div, inv_inv, add_sub_cancel_left,
    Real.sqrt_sq hs, f, abs_of_nonneg hs]
  field_simp
  ring

end Fast.Gevrey
