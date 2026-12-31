import Fast.GevreyClosure

/-!
# Gevrey control of the paper's cutoff

We remove the absolute value in the argument by using two disjoint
transitions. Multiplication by the identity is only needed on [-2,2].
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Nat

namespace Fast.Gevrey

def denominator (s : ℝ) := b (2*s) + b (2-2*s)
def ψ (s : ℝ) := b (2*s) / denominator s
def f (x : ℝ) := x * ψ (|x|-1)
def g (x : ℝ) := f x - x

theorem b_nonneg (x : ℝ) : 0 ≤ b x := by
  unfold b bump
  split <;> positivity

theorem b_lower {x : ℝ} (hx : 1 ≤ x) : Real.exp (-1) ≤ b x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [b, bump, if_pos hp, Real.exp_le_exp]
  exact neg_le_neg (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))

theorem denominator_lower (s : ℝ) : Real.exp (-1) ≤ denominator s := by
  unfold denominator
  by_cases h : 1 ≤ 2*s
  · exact (b_lower h).trans (le_add_of_nonneg_right (b_nonneg _))
  · exact (b_lower (by linarith : 1 ≤ 2-2*s)).trans (le_add_of_nonneg_left (b_nonneg _))

theorem denominator_pos (s : ℝ) : 0 < denominator s :=
  (Real.exp_pos _).trans_le (denominator_lower s)

theorem psi_zero {s : ℝ} (hs : s ≤ 0) : ψ s = 0 := by
  rw [ψ, b, bump_of_nonpos (show 2*s ≤ 0 by linarith), zero_div]

theorem psi_one {s : ℝ} (hs : 1 ≤ s) : ψ s = 1 := by
  rw [ψ, div_eq_iff (denominator_pos _).ne', one_mul]
  unfold denominator
  rw [show b (2-2*s) = 0 from bump_of_nonpos (by linarith) _, add_zero]

theorem psi_unit (s : ℝ) : ψ s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (b_nonneg _) (denominator_pos _).le, ?_⟩
  rw [ψ, div_le_iff₀ (denominator_pos _), one_mul]
  exact le_add_of_nonneg_right (b_nonneg _)

theorem controlled_psi : Controlled ψ := by
  have h₀ := controlled_b.comp_mul 2
  have h₁ : Controlled (fun s => b (2-2*s)) := by
    simpa only [neg_mul, sub_eq_add_neg] using controlled_b.affine (-2) 2
  have hd : Controlled denominator := h₀.add h₁
  unfold ψ
  simp only [div_eq_mul_inv]
  exact h₀.mul (hd.inv (Real.exp_pos _) denominator_lower)

theorem f_zero {x : ℝ} (hx : |x| ≤ 1) : f x = 0 := by
  rw [f, psi_zero (sub_nonpos.mpr hx), mul_zero]

theorem f_eq {x : ℝ} (hx : 2 ≤ |x|) : f x = x := by
  rw [f, psi_one (by linarith : 1 ≤ |x|-1), mul_one]

theorem f_odd (x : ℝ) : f (-x) = -f x := by
  simp [f]

theorem f_flat (n : ℕ) : iteratedDeriv n f 0 = 0 := by
  have he : f =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with y hy
    exact f_zero (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  rw [he.iteratedDeriv_eq n, iterated_zero]; rfl

theorem g_zero {x : ℝ} (hx : 2 ≤ |x|) : g x = 0 :=
  sub_eq_zero.mpr (f_eq hx)

theorem g_norm (x : ℝ) : ‖g x‖ ≤ 2 := by
  by_cases h : 2 ≤ |x|
  · rw [g_zero h, norm_zero]; norm_num
  rw [g, f, ← mul_sub_one, Real.norm_eq_abs, abs_mul]
  have hu := psi_unit (|x|-1)
  have hs : |ψ (|x|-1) - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans (le_of_not_ge h)

theorem compact_g : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
  intro x hx
  exact abs_le.mp (le_of_not_ge (fun h => hx (g_zero h)))

private def window (x : ℝ) := ψ (x-1) + ψ (-x-1) + (-1)

private theorem g_window : g = fun x => x * window x := by
  funext x
  unfold g f window
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, psi_zero (by linarith : -x-1 ≤ 0)]
    ring
  · rw [abs_of_neg (lt_of_not_ge hx), psi_zero (by linarith : x-1 ≤ 0)]
    ring

private theorem controlled_const_minus_one : Controlled (fun _ => -1) := by
  refine ⟨contDiff_const, 1, le_rfl, ?_⟩
  intro x n
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
      iterated_zero, Pi.zero_apply, norm_zero, one_pow, one_mul]
    exact (weight_pos _).le

private theorem controlled_window : Controlled window := by
  have h₁ : Controlled (fun x => ψ (x-1)) := by
    simpa only [sub_eq_add_neg, add_comm] using controlled_psi.comp_add (-1)
  have h₂ : Controlled (fun x => ψ (-x-1)) := by
    simpa only [sub_eq_add_neg, add_comm, neg_one_mul] using controlled_psi.affine (-1) (-1)
  exact (h₁.add h₂).add controlled_const_minus_one

private theorem id_local {x : ℝ} (h : |x| ≤ 2) : Bound id 2 x := by
  intro n
  match n with
  | 0 => simpa using h
  | 1 => norm_num
  | n + 2 =>
    rw [iteratedDeriv_succ', deriv_id', iteratedDeriv_succ', deriv_const',
      show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iterated_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (weight_pos _).le

theorem controlled_g : Controlled g := by
  obtain ⟨hc,A,ha,hf⟩ := controlled_window
  refine ⟨?_,2*(2*A), by linarith, ?_⟩
  · rw [g_window]
    exact contDiff_id.mul hc
  intro x n
  by_cases h : |x| ≤ 2
  · rw [g_window]
    exact (id_local h).mul (hf x) contDiff_id hc (by norm_num) ha n
  · have he : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge h))] with z hz
      exact g_zero (le_of_lt hz)
    rw [he.iteratedDeriv_eq n, iterated_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (weight_pos _).le

theorem smooth_f : ContDiff ℝ ∞ f := by
  have e : f = fun x => g x + x := by funext x; simp [g]
  rw [e]
  exact controlled_g.1.add contDiff_id

/-- The derivative estimate for the compact correction in the paper. -/
theorem gevrey_filter :
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n g x‖ ≤ C ^ (n+1) * (n ! : ℝ) ^ (1 + alpha) := by
  obtain ⟨hc,C,hC,h⟩ := controlled_g
  exact ⟨hc, compact_g, C, hC, fun n x => by rw [← weight_eq]; exact h x n⟩

end Fast.Gevrey
