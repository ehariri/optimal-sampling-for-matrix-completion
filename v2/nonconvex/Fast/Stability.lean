import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of a dyadic iteration

The same linear perturbation D is used throughout. Stage k maps scale a k to
scale a (k+1). X is the computed sequence, Y a reference sequence, u the
reference inputs, and w the input residuals. The theorem controls their
difference from the initial point onwards. It requires a projected estimate
only along discrepancies that are still inside the induction bound.

The Taylor estimate and the estimate for the projected perturbation are
hypotheses. This file makes no independence assumptions.
-/

open Filter Topology
namespace Fast.Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n C δ ρ b a : ℝ}

/-- Smallness conditions. The Taylor estimate need only hold on the ball of
radius b times the new scale. -/
structure Budget (n C δ ρ b : ℝ) : Prop where
  n_nonneg : 0 ≤ n
  C_nonneg : 0 ≤ C
  δ_nonneg : 0 ≤ δ
  ρ_nonneg : 0 ≤ ρ
  ρ_le_one : ρ ≤ 1
  radius : (2 * n + 1) * ρ ≤ b
  small : C * (2 * δ + ρ) + C * (2 * n + 1) ^ 2 * ρ + ρ ≤ 1

/-- A sufficient condition for the projected estimate, based on a bound
between consecutive projections and a bound on the previous normal part. -/
theorem projected_of_sandwich {D P Q : E →ₗ[ℝ] E} {e : E} {δ₀ η : ℝ}
    (hn : 0 ≤ n) (hD : ∀ z, ‖D z‖ ≤ n * ‖z‖)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (hsand : ∀ z, ‖P (D (Q z))‖ ≤ δ₀ * ‖z‖)
    (hnormal : ‖e - Q e‖ ≤ η * ‖e‖) (hδ : δ₀ + n * η ≤ δ) :
    ‖P (D e)‖ ≤ δ * ‖e‖ := by
  have hdiff : ‖P (D e) - P (D (Q e))‖ ≤ n * (η * ‖e‖) := by
    rw [← map_sub, ← map_sub]
    exact (hP _).trans ((hD _).trans (mul_le_mul_of_nonneg_left hnormal hn))
  linarith only [hdiff, hsand e, norm_le_norm_sub_add (P (D e)) (P (D (Q e))),
    mul_le_mul_of_nonneg_right hδ (norm_nonneg e)]

/-- The full perturbation may be large relative to the previous error.
Only its projection appears in the first-order term. -/
theorem input_bounds (h : Budget n C δ ρ b) (ha : 0 < a)
    {D P : E →ₗ[ℝ] E} {e w : E}
    (hD : ∀ z, ‖D z‖ ≤ n * ‖z‖) (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (he : ‖e‖ ≤ ρ * (2 * a)) (hw : ‖w‖ ≤ ρ ^ 2 * a)
    (hproj : ‖P (D e)‖ ≤ δ * ‖e‖) :
    ‖D e + w‖ ≤ (2 * n + 1) * ρ * a ∧
    ‖P (D e + w)‖ ≤ (2 * δ + ρ) * ρ * a := by
  constructor
  · have hw' : ρ ^ 2 * a ≤ ρ * a := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right h.ρ_nonneg h.ρ_le_one) ha.le
    linarith only [norm_add_le (D e) w, (hD e).trans
      (mul_le_mul_of_nonneg_left he h.n_nonneg), hw.trans hw']
  · rw [map_add]
    linarith only [norm_add_le (P (D e)) (P w), hproj.trans
      (mul_le_mul_of_nonneg_left he h.δ_nonneg), (hP w).trans hw]

/-- L = LP, together with the LP bound, controls L by the norm after
projection. No estimate on the unprojected noise enters this bound. -/
theorem derivative_bound {P L : E →ₗ[ℝ] E}
    (hkill : ∀ z, L (z - P z) = 0) (hL : ∀ z, ‖L (P z)‖ ≤ C * ‖z‖)
    (z : E) : ‖L z‖ ≤ C * ‖P z‖ := by
  have heq (v : E) : L v = L (P v) := by
    have hv := hkill v
    rw [map_sub, sub_eq_zero] at hv
    exact hv
  exact (congrArg norm ((heq z).trans (heq (P z)))).le.trans (hL (P z))

/-- One physical update, with both an input residual and an output
implementation error. The reference output is F u. -/
theorem one_step (h : Budget n C δ ρ b) (ha : 0 < a)
    {D P L : E →ₗ[ℝ] E} {F : E → E} {e w u x : E}
    (hD : ∀ z, ‖D z‖ ≤ n * ‖z‖) (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (he : ‖e‖ ≤ ρ * (2 * a)) (hw : ‖w‖ ≤ ρ ^ 2 * a)
    (hproj : ‖P (D e)‖ ≤ δ * ‖e‖)
    (hkill : ∀ z, L (z - P z) = 0) (hL : ∀ z, ‖L (P z)‖ ≤ C * ‖z‖)
    (hTaylor : ∀ z, ‖z‖ ≤ b * a →
      ‖F (u + z) - F u - L z‖ ≤ C * ‖z‖ ^ 2 / a)
    (hnum : ‖x - F (u + (D e + w))‖ ≤ ρ ^ 2 * a) :
    ‖x - F u‖ ≤ ρ * a := by
  let d := D e + w
  obtain ⟨hd, hp⟩ := input_bounds h ha hD hP he hw hproj
  have hrad : ‖d‖ ≤ b * a := hd.trans (mul_le_mul_of_nonneg_right h.radius ha.le)
  have hlin : ‖L d‖ ≤ C * ((2 * δ + ρ) * ρ * a) :=
    (derivative_bound hkill hL d).trans (mul_le_mul_of_nonneg_left hp h.C_nonneg)
  have hrem : ‖F (u + d) - F u - L d‖ ≤ C * (2 * n + 1) ^ 2 * ρ ^ 2 * a := by
    calc
      _ ≤ C * ‖d‖ ^ 2 / a := hTaylor d hrad
      _ ≤ C * ((2 * n + 1) * ρ * a) ^ 2 / a :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hd 2) h.C_nonneg)
          ha.le
      _ = _ := by field_simp
  have htri : ‖x - F u‖ ≤ ‖x - F (u + d)‖ + ‖F (u + d) - F u‖ := by
    rw [← sub_add_sub_cancel x (F (u + d)) (F u)]
    exact norm_add_le _ _
  have htotal := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.ρ_nonneg ha.le)
  change ‖x - F (u + d)‖ ≤ ρ ^ 2 * a at hnum
  linarith only [htri, hnum, norm_le_norm_sub_add (F (u + d) - F u) (L d),
    hlin, hrem, htotal]

/-- Explicit formula for the scale with indexing starting at zero. -/
theorem scale_formula {s : ℕ → ℝ} (half : ∀ k, s k = 2 * s (k + 1)) (k : ℕ) :
    s k = s 0 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    linarith only [half k]

/-- Stability induction along the actual trajectory. All inequalities involving
the computed discrepancy can be conditional on the previous bound. -/
theorem dyadic_stability (h : Budget n C δ ρ b)
    {s : ℕ → ℝ} (h₀ : 0 < s 0) (half : ∀ k, s k = 2 * s (k + 1))
    {D : E →ₗ[ℝ] E} {P L : ℕ → E →ₗ[ℝ] E} {F : ℕ → E → E}
    {X Y u w : ℕ → E}
    (hstart : ‖X 0 - Y 0‖ ≤ ρ * s 0)
    (hD : ∀ z, ‖D z‖ ≤ n * ‖z‖)
    (hP : ∀ k z, ‖P k z‖ ≤ ‖z‖)
    (hproj : ∀ k, ‖X k - Y k‖ ≤ ρ * s k →
      ‖P k (D (X k - Y k))‖ ≤ δ * ‖X k - Y k‖)
    (hkill : ∀ k z, L k (z - P k z) = 0)
    (hL : ∀ k z, ‖L k (P k z)‖ ≤ C * ‖z‖)
    (hTaylor : ∀ k z, ‖z‖ ≤ b * s (k + 1) →
      ‖F k (u k + z) - F k (u k) - L k z‖ ≤ C * ‖z‖ ^ 2 / s (k + 1))
    (href : ∀ k, Y (k + 1) = F k (u k))
    (hw : ∀ k, ‖w k‖ ≤ ρ ^ 2 * s (k + 1))
    (hnum : ∀ k, ‖X k - Y k‖ ≤ ρ * s k →
      ‖X (k + 1) - F k (u k + (D (X k - Y k) + w k))‖ ≤ ρ ^ 2 * s (k + 1)) :
    ∀ k, ‖X k - Y k‖ ≤ ρ * s k := by
  intro k
  induction k with
  | zero => exact hstart
  | succ k ih =>
    have hpos : 0 < s (k+1) := by rw [scale_formula half]; positivity
    have hin : ‖X k - Y k‖ ≤ ρ * (2 * s (k+1)) := by rw [← half k]; exact ih
    rw [href k]
    exact one_step h hpos hD (hP k) hin (hw k) (hproj k ih) (hkill k) (hL k)
      (hTaylor k) (hnum k ih)

omit [NormedSpace ℝ E]

/-- A finite-iteration accuracy bound. -/
theorem target_error {X Y : ℕ → E} {M : E} {K : ℝ} {s : ℕ → ℝ}
    (half : ∀ k, s k = 2 * s (k + 1))
    (hstable : ∀ k, ‖X k - Y k‖ ≤ ρ * s k)
    (hmodel : ∀ k, ‖Y k - M‖ ≤ K * s k) (k : ℕ) :
    ‖X k - M‖ ≤ (ρ + K) * s 0 * (1 / 2 : ℝ) ^ k := by
  calc
    _ ≤ ‖X k - Y k‖ + ‖Y k - M‖ := by
      rw [← sub_add_sub_cancel (X k) (Y k) M]
      exact norm_add_le _ _
    _ ≤ ρ * s k + K * s k := add_le_add (hstable k) (hmodel k)
    _ = _ := by rw [← add_mul, scale_formula half k, mul_assoc]

/-- In particular, a reference controlled at the dyadic scale implies exact
convergence of the computed sequence. -/
theorem convergence {X Y : ℕ → E} {M : E} {K : ℝ} {s : ℕ → ℝ}
    (half : ∀ k, s k = 2 * s (k + 1))
    (hstable : ∀ k, ‖X k - Y k‖ ≤ ρ * s k)
    (hmodel : ∀ k, ‖Y k - M‖ ≤ K * s k) :
    Tendsto X atTop (𝓝 M) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) (target_error half hstable hmodel)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [mul_zero] using hpow.const_mul ((ρ + K) * s 0)

end Fast.Stability
