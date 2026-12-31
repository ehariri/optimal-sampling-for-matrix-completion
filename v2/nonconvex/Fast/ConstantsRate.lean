import Fast.ComparisonCertificate
import Fast.NumericsJacobi
import Fast.Raw

/-!
# A common choice of all scalar tolerances

C is a uniform bound for the filter Taylor maps and for the local
weights, including the factor of two in the update. Every other
constant here depends only on C and the universal filter and trace
constants. Including a dimension threshold in the sampling constant
ensures that small dimensions automatically fall in the saturation
case. In the sparse regime the only logarithm is log n.
-/

open Fast.Comparison Fast.Comparison.Spectral
noncomputable section
namespace Fast.Constants

def delta : ℝ := 1 / (64*kernelConstant)

def eta (C : ℝ) : ℝ := min (delta/750) (1/(32*C))

def theta (C : ℝ) : ℝ := eta C / (32*C^2*Raw.B^2)

def threshold (C : ℝ) : ℝ :=
  max 4096 (max C (max (2*kernelConstant) (max Numerics.coreLip (1/eta C))))

def sample (C : ℝ) : ℝ :=
  max (2*threshold C) (max (32768 / delta^2) (8192 / (theta C)^2))

variable {n r : ℕ} {C μ p : ℝ}

theorem kernel_pos : 0 < kernelConstant := zero_lt_one.trans_le kernel_spec.1

theorem delta_pos : 0 < delta := by
  have := kernel_pos
  unfold delta
  positivity

theorem delta_le : delta ≤ 1/64 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [kernel_spec.1]

theorem eta_pos (hC : 2 ≤ C) : 0 < eta C := by
  have := delta_pos
  unfold eta
  positivity

theorem series (hC : 2 ≤ C) : Small (eta C) C Gevrey.alpha := by
  have h₁ : eta C ≤ delta/750 := min_le_left _ _
  have h₂ : eta C ≤ 1/(32*C) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₂
  exact ⟨(eta_pos hC).le,by linarith only [h₁,delta_le],by linarith only [hC],
    by linarith only [h₂],Gevrey.alpha_pos.le,by norm_num [Gevrey.alpha]⟩

theorem contraction (C : ℝ) :
    2*kernelConstant * (delta + 30 * (25 * eta C)) ≤ 1/8 := by
  have hk := kernel_pos
  have h : 750*eta C ≤ delta := by
    linarith only [show eta C ≤ delta/750 from min_le_left _ _]
  have h₁ : 2*kernelConstant * (delta + 30 * (25 * eta C)) ≤ 2*kernelConstant * (2*delta) :=
    mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  refine h₁.trans ?_
  rw [delta]
  field_simp
  norm_num

theorem theta_pos (hC : 2 ≤ C) : 0 < theta C := by
  have := eta_pos hC
  have := Raw.B_one
  unfold theta
  positivity

theorem theta_le (hC : 2 ≤ C) : theta C ≤ 1 := by
  have hb := Raw.B_one
  have hc : 1 ≤ C^2 := one_le_pow₀ (by linarith only [hC])
  have hbb : 1 ≤ Raw.B^2 := one_le_pow₀ hb
  have h : 1 ≤ C^2 * Raw.B^2 := one_le_mul_of_one_le_of_one_le hc hbb
  rw [theta, div_le_iff₀ (by positivity)]
  linarith only [h, (series hC).η_le]

theorem tail (hC : 2 ≤ C) : 32*C^2*Raw.B^2*theta C ≤ eta C := by
  have := Raw.B_one
  rw [theta, mul_div_cancel₀ _ (by positivity)]

theorem threshold_ge (C : ℝ) : 4096 ≤ threshold C := le_max_left _ _

theorem sample_ge (C : ℝ) : 2 * threshold C ≤ sample C := le_max_left _ _

theorem sample_pos (C : ℝ) : 0 < sample C := by
  linarith only [threshold_ge C,sample_ge C]

theorem half_le_log (hn : 2 ≤ n) : 1/2 ≤ Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (by linarith only [Real.log_two_gt_d9])
    (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn')

theorem cutoff_pos (hn : 2 ≤ n) : 0 < cutoff n := by
  have h := half_le_log hn
  have hl : 0 < Real.log n := by linarith only [h]
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hl) (Real.log_pos (by norm_num)))

theorem cutoff_log (hn : 2 ≤ n) : (cutoff n:ℝ) ≤ 256 * Real.log n := by
  have h := half_le_log hn
  have hl : 0 < Real.log n := by linarith only [h]
  have h₂ : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hu : 100 * Real.log n / Real.log 2 ≤ 100 * Real.log n / (1/2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂
  have hceil : (cutoff n:ℝ) < 100 * Real.log n / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  linarith only [h,hceil,hu]

/-- If the sparse rate fits inside a probability, the sample constant
already enforces all universal lower bounds on the dimension. -/
theorem sparse_size (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (hp : p ≤ 1)
    (hs : sample C * μ * r * Real.log n / n ≤ p) :
    threshold C ≤ (n:ℝ) ∧ μ*r ≤ (n:ℝ) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl := half_le_log hn
  have hl' : 0 ≤ Real.log n := by linarith only [hl]
  have ht := threshold_ge C
  have ht' : 0 ≤ threshold C := by linarith only [ht]
  have h : threshold C * (μ*r) ≤ (n:ℝ) := by
    calc
      _ = (2*threshold C) * μ * r * (1/2) := by ring
      _ ≤ sample C * μ * r * Real.log n := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sample_ge C) (by positivity)) (by positivity))
        hl (by norm_num) (by have := sample_pos C; positivity)
      _ ≤ (n:ℝ) := (div_le_iff₀ (by positivity)).mp (hs.trans hp) |>.trans_eq (one_mul _)
  exact ⟨(le_mul_of_one_le_right ht' (one_le_mul_of_one_le_of_one_le hμ hr')).trans h,
    (le_mul_of_one_le_left (by positivity) (by linarith only [ht] : 1 ≤ threshold C)).trans h⟩

theorem rip_rate (hn : 2 ≤ n) (hμ : 1 ≤ μ)
    (hs : sample C * μ * r * Real.log n / n ≤ p) :
    (16384 / delta^2) * μ * r * Real.log (2*n) / n ≤ p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log (2*n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn']
  have hs' : 32768 / delta^2 ≤ sample C :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hs
  calc
    _ ≤ (16384 / delta^2) * μ * r * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (32768 / delta^2) * μ * r * Real.log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (by positivity))
        (by positivity)) (Real.log_natCast_nonneg n)

theorem raw_rate (hC : 2 ≤ C) (hn : 2 ≤ n) (hμ : 1 ≤ μ) (hp : 0 < p)
    (hs : sample C * μ * r * Real.log n / n ≤ p) :
    32 * (cutoff n:ℝ) * ((μ*r/n)/p) ≤ (theta C)^2 := by
  have hθ := theta_pos hC
  have hs' : 8192 / (theta C)^2 ≤ sample C :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ (by positivity)] at hs'
  rw [← mul_div_assoc,div_le_iff₀ hp]
  calc
    _ ≤ 32 * (256 * Real.log n) * (μ*r/n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cutoff_log hn) (by norm_num)) (by positivity)
    _ = 8192 * (μ*r*Real.log n/n) := by ring
    _ ≤ sample C * (theta C)^2 * (μ*r*Real.log n/n) :=
      mul_le_mul_of_nonneg_right hs'
        (div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg n)) (by positivity))
    _ = (theta C)^2 * (sample C * μ * r * Real.log n / n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)

end Fast.Constants
