import Fast.Constants

/-!
# Rounded sample size and saturation

The real sampling parameter for a uniform m-subset is m/n². Rounding
the logarithmic count upward and capping it at n² gives either the
sparse regime proved in Fast.Constants or exact observation.
-/

open Fast.Recovery
noncomputable section
namespace Fast.Constants

variable {n r m : ℕ} {C μ : ℝ}

def fraction (n m : ℕ) : ℝ := (m:ℝ)/(n:ℝ)^2

def count (n r : ℕ) (μ C : ℝ) : ℕ :=
  min (n^2) ⌈sample C * μ * n * r * Real.log n⌉₊

def bernoulliRate (n r : ℕ) (μ C : ℝ) : ℝ :=
  min 1 (sample C * μ * r * Real.log n / n)

theorem count_le (n r : ℕ) (μ C : ℝ) : count n r μ C ≤ n^2 := min_le_left _ _

theorem bernoulliRate_le (n r : ℕ) (μ C : ℝ) : bernoulliRate n r μ C ≤ 1 := min_le_left _ _

theorem fraction_eq (hn : 0 < n) (m : ℕ) : fraction n m * (n:ℝ)^2 = m :=
  div_mul_cancel₀ _ (by positivity)

theorem fraction_le (hn : 0 < n) (hm : m ≤ n^2) : fraction n m ≤ 1 := by
  exact (div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr (by exact_mod_cast hm)

/-- Rounding costs at most a factor of two, uniformly in the rank. -/
theorem count_bound (C : ℝ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) :
    (count n r μ C : ℝ) ≤ 2 * sample C * μ * n * r * Real.log n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hD : 2 ≤ sample C := by linarith only [sample_ge C, threshold_ge C]
  have h : 1 ≤ sample C * μ * n * r * Real.log n := by
    calc
      (1:ℝ) = 2 * 1 * 1 * 1 * (1/2) := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul hD hμ (by norm_num) (by positivity))
          hn' (by norm_num) (by positivity)) hr' (by norm_num) (by positivity))
        (half_le_log hn) (by norm_num) (by positivity)
  have hceil := Nat.ceil_lt_add_one (zero_le_one.trans h)
  refine (Nat.cast_le.mpr (min_le_right (n^2) ⌈sample C * μ * n * r * Real.log n⌉₊)).trans ?_
  linarith only [h,hceil]

/-- Any larger uniform sample size also works. Its mean fraction is
used directly in the Bernoulli estimate before conditioning. -/
theorem fixed_setup (hC : 2 ≤ C) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    (hm : m ≤ n^2) (hs : sample C * μ * n * r * Real.log n ≤ m) :
    Setup n r μ (fraction n m) C (eta C) delta (theta C) := by
  apply setup hC hn hr hμ (fraction_le (by omega) hm)
  unfold fraction
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hm' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  convert hm' using 1
  ring

theorem fixed_cases (hC : 2 ≤ C) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    (hm : m ≤ n^2) (hs : count n r μ C ≤ m) :
    m = n^2 ∨ Setup n r μ (fraction n m) C (eta C) delta (theta C) := by
  rcases min_le_iff.mp hs with h | h
  · exact Or.inl (Nat.le_antisymm hm h)
  · exact Or.inr (fixed_setup hC hn hr hμ hm (Nat.ceil_le.mp h))

theorem bernoulli_cases (hC : 2 ≤ C) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    {p : ℝ} (hp : p ≤ 1) (hs : bernoulliRate n r μ C ≤ p) :
    p = 1 ∨ Setup n r μ p C (eta C) delta (theta C) := by
  rcases min_le_iff.mp hs with h | h
  · exact Or.inl (le_antisymm hp h)
  · exact Or.inr (setup hC hn hr hμ hp h)

/-- A mask of full size returns the target directly in observation units. -/
theorem saturated {Ω : Finset (Entry n)} (hm : Ω.card = n^2) (X : Mat n) :
    observe Ω X = X := by
  have h : Ω = Finset.univ := Finset.eq_univ_of_card Ω (by simpa [Entry,sq] using hm)
  rw [h]
  exact (saturation X).1

theorem sampling_constants (hC : 2 ≤ C) :
    ∃ D η δ θ : ℝ, 0 < D ∧ 0 < η ∧ 0 < δ ∧ 0 < θ ∧
      ∀ (n r : ℕ) (μ : ℝ), 2 ≤ n → 1 ≤ r → 1 ≤ μ →
        (∀ p : ℝ, p ≤ 1 → min 1 (D * μ * r * Real.log n / n) ≤ p →
          p = 1 ∨ Setup n r μ p C η δ θ) ∧
        ∀ m : ℕ, m ≤ n^2 → min (n^2) ⌈D * μ * n * r * Real.log n⌉₊ ≤ m →
          m = n^2 ∨ Setup n r μ (fraction n m) C η δ θ := by
  refine ⟨sample C,eta C,delta,theta C,sample_pos C,eta_pos hC,delta_pos,theta_pos hC,?_⟩
  intro n r μ hn hr hμ
  exact ⟨fun _ => bernoulli_cases hC hn hr hμ,fun _ => fixed_cases hC hn hr hμ⟩

end Fast.Constants
