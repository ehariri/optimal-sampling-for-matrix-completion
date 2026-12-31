import Fast.RectMinimaxRate

/-!
# One budget for both uniform sampling laws

The same integer counts the observations for a uniform subset and the
expected observations for Bernoulli sampling. The decoder is the law of
the limit of the physical nonconvex algorithm and is fixed before the
matrix is chosen. The physical implementation remains available at every
positive tolerance.
-/

noncomputable section
namespace Fast.RectMinimax

open RecoveryMatrix LowerBound Rect

private theorem rounded_spend {n m r : ℕ} {μ D : ℝ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (hD : 0 ≤ D) :
    (min (n*m) ⌈D * μ * (n:ℝ) * r * Real.log (2*n)⌉₊ : ℕ) ≤
      (2*D+1) * min ((n:ℝ)*m) (μ * r * n * Real.log n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Constants.half_le_log hn
  have hlog' : Real.log (2*n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hn']
  have hunit : 1 ≤ μ * r * n * Real.log n := by
    have hu := mul_le_mul (mul_le_mul hμ hr' (by norm_num) (by positivity))
      hn' (by norm_num) (by positivity)
    have hh := mul_le_mul hu hlog (by norm_num) (by positivity)
    norm_num at hh
    exact hh
  have hround := Nat.ceil_lt_add_one
    (show 0 ≤ D * μ * (n:ℝ) * r * Real.log (2*n) from
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hn'])))
  rw [Nat.cast_min, Nat.cast_mul]
  rcases le_total ((n:ℝ)*m) (μ * r * n * Real.log n) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) (by linarith only [hD]))
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans (hround.le.trans ?_)
    have hscale := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ D * μ * (n:ℝ) * r by positivity)
    linarith only [hscale,hunit]

private theorem fixed_confidence {N : ℕ} (hN : 2 ≤ N) :
    (9:ℝ)/10 ≤ 1 - 1/(N:ℝ)^10 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^10)
    (pow_le_pow_left₀ (by norm_num) hn 10)
  linarith only [h]

/-- Uniform Bernoulli sampling and a uniform subset attain the same
capped order. The common estimator uses only the dimensions, rank,
sampling probability, observations and its independent randomness. -/
theorem attainment :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n m r : ℕ) (μ : ℝ) (_ : m ≤ n) (_ : 2 ≤ r) (_ : r ≤ m), 1 ≤ μ →
      letI : NeZero (max n m) := ⟨by omega⟩
      ∃ (k : ℕ) (p : ℝ), k ≤ n*m ∧ 0 ≤ p ∧ p ≤ 1 ∧
        p * ((n:ℝ)*m) = k ∧
        (k:ℝ) ≤ C * min ((n:ℝ)*m) (μ * r * n * Real.log n) ∧
        ∀ (M : Mat n m) (S : CompactSVD M r), Incoherent S μ →
          Physical S μ p ∧
          9/10 ≤ MaskAverage.bernoulli p (success (decoder r p) M) ∧
          9/10 ≤ MaskAverage.fixed k (success (decoder r p) M) := by
  obtain ⟨A,U⟩ := Sums.universal
  let D := Constants.sample A
  have hD : 0 ≤ D := (Constants.sample_pos A).le
  refine ⟨2*D+1, by linarith only [hD], ?_⟩
  intro n m r μ hmn hr hrm hμ
  haveI : NeZero (max n m) := ⟨by omega⟩
  have hn : 2 ≤ n := by omega
  have hN : 2 ≤ max n m := by omega
  have ha : 1 ≤ n := by omega
  have hb : 1 ≤ m := by omega
  have hr' : 1 ≤ r := by omega
  let k := min (n*m) ⌈D * μ * (n:ℝ) * r * Real.log (2*n)⌉₊
  let p := fraction n m k
  have hk : k ≤ n*m := min_le_left _ _
  have hp : 0 ≤ p := by unfold p fraction; positivity
  have hp' : p ≤ 1 := fraction_le ha hb hk
  have he : p * ((n:ℝ)*m) = k := by
    rw [← Nat.cast_mul]
    exact fraction_eq ha hb k
  have hs : min 1 (D * μ * r * Real.log (2*(max n m:ℕ)) / (min n m:ℕ)) ≤ p := by
    apply count_to_rate ha hb hk
    rw [max_eq_left hmn]
  refine ⟨k,p,hk,hp,hp',he,rounded_spend hn hr' hμ hD,?_⟩
  intro M S inc
  have h := at_rate U hN hr' hμ inc hp' hs
  exact ⟨physical_at_rate U hN hr' hμ inc hp' hs,
    (fixed_confidence hN).trans (bernoulli_success hp hp' h),
    (fixed_confidence hN).trans (uniform_success hk h)⟩

end Fast.RectMinimax
