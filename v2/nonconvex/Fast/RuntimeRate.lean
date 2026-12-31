import Fast.Runtime
import Fast.ConstantsSampling

/-!
# The rounded and Bernoulli sampling budgets

The upper count for Bernoulli masks is used only to state the work
bound as a function of the prescribed sampling rate. The count with
the realized number of observations is valid without this event.
-/

open Fast.Constants
noncomputable section
namespace Fast.Runtime

variable {n m r : ℕ} {C μ ε : ℝ}

theorem bernoulli_count (hn : 2 ≤ n) (hμ : 1 ≤ μ)
    (hm : (m:ℝ) ≤ 2 * bernoulliRate n r μ C * (n:ℝ)^2) :
    (m:ℝ) ≤ 2 * sample C * μ * n * r * Real.log (2*n) := by
  have hD := sample_pos C
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : Real.log n ≤ Real.log (2*n) := Real.log_le_log hn' (by linarith only [hn'])
  apply hm.trans
  calc
    _ ≤ 2 * (sample C * μ * r * Real.log n / n) * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) (sq_nonneg _)
    _ = 2 * sample C * μ * n * r * Real.log n := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem uniform_count (C : ℝ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) :
    (count n r μ C:ℝ) ≤ 2 * sample C * μ * n * r * Real.log (2*n) := by
  have hD := sample_pos C
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : Real.log n ≤ Real.log (2*n) := Real.log_le_log hn' (by linarith only [hn'])
  exact (count_bound C hn hr hμ).trans (mul_le_mul_of_nonneg_left hl (by positivity))

/-- Count the full mask by copying it and every smaller mask by the
primitive schedule. -/
def scheduled (n m r : ℕ) (ε : ℝ) :=
  if m = n^2 then copyWork n else operations n m r ε

theorem scheduled_bound (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (he : 0 < ε) (he' : ε < 1) :
    (scheduled n m r ε : ℝ) ≤
      24002400 * ((m:ℝ)*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε) := by
  unfold scheduled
  split
  · next h =>
    subst m
    push_cast
    exact (copy_bound (by omega) hr he he').1
  · exact operations_bound hn hr hrn he he'

theorem bernoulli_work (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (he : 0 < ε) (he' : ε < 1) (hμ : 1 ≤ μ)
    (hm : (m:ℝ) ≤ 2 * bernoulliRate n r μ C * (n:ℝ)^2) :
    (operations n m r ε : ℝ) ≤
      72007200 * sample C * μ * n * (r:ℝ)^2 * Real.log (2*n)^2 * Real.log (2*r/ε) := by
  have hD : 2 ≤ sample C := by linarith only [sample_ge C,threshold_ge C]
  exact at_budget hn hr he he' hD hμ (bernoulli_count hn hμ hm)
    (operations_bound hn hr hrn he he')

theorem uniform_work (C : ℝ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (he : 0 < ε) (he' : ε < 1) (hμ : 1 ≤ μ) :
    (scheduled n (count n r μ C) r ε : ℝ) ≤
      72007200 * sample C * μ * n * (r:ℝ)^2 * Real.log (2*n)^2 * Real.log (2*r/ε) := by
  have hD : 2 ≤ sample C := by linarith only [sample_ge C,threshold_ge C]
  exact at_budget hn hr he he' hD hμ (uniform_count C hn hr hμ)
    (scheduled_bound hn hr hrn he he')

theorem saturated_work (hn : 2 ≤ n) (hr : 1 ≤ r)
    (he : 0 < ε) (he' : ε < 1) (hμ : 1 ≤ μ)
    (hs : bernoulliRate n r μ C = 1) :
    (copyWork n : ℝ) ≤
      72007200 * sample C * μ * n * (r:ℝ)^2 * Real.log (2*n)^2 * Real.log (2*r/ε) := by
  have hD : 2 ≤ sample C := by linarith only [sample_ge C,threshold_ge C]
  have hm : ((n^2:ℕ):ℝ) ≤ 2 * bernoulliRate n r μ C * (n:ℝ)^2 := by
    rw [hs, Nat.cast_pow]
    linarith only [sq_nonneg (n:ℝ)]
  apply at_budget hn hr he he' hD hμ (bernoulli_count hn hμ hm)
  rw [Nat.cast_pow]
  exact (copy_bound (by omega) hr he he').1

end Fast.Runtime

