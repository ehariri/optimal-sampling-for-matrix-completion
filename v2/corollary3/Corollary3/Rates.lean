import MatrixCompletion.NAEnvelope

/-! # Corollary 3: sampling with a known incoherence bound

The budget is the infimum over nonadaptive sampling laws and decoders for
the whole incoherence class. The error probability here is at most 1/10.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section

/-- The five mask models, with total entries as the saturation level. -/
def corollary3Rate (d : Model) (n m r : ℕ) (μ : ℝ) : ℝ :=
  match d with
  | .bernoulli | .successive => min ((n : ℝ) * m) (μ * r * n * Real.log n)
  | .joint | .fixed => min ((n : ℝ) * m) (μ * r * n * Real.log r)
  | .deterministic => (n : ℝ) * m

/-- Both logarithm arguments at error 1/10 lie between x and 20x, where
x is the larger dimension for entries and the rank for joint masks. -/
private theorem compare_capped_logs {x y c a : ℝ} (hx : 2 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 20 * x) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    min c (a * Real.log x) ≤ min c (a * Real.log y) ∧
    min c (a * Real.log y) ≤ 8 * min c (a * Real.log x) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := xp.trans_le hxy
  have aux : 20 ≤ x ^ 7 :=
    (by norm_num : (20 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hx 7)
  have hpow : y ≤ x ^ 8 := by
    rw [show 8 = 7 + 1 by rfl, pow_succ]
    exact hy.trans (mul_le_mul_of_nonneg_right aux xp.le)
  have hlog : Real.log y ≤ 8 * Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log yp hpow
  refine ⟨min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log xp hxy) ha), ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
  refine min_le_min (le_mul_of_one_le_left hc (by norm_num)) ?_
  rw [mul_left_comm (8 : ℝ) a]
  exact mul_le_mul_of_nonneg_left hlog ha

/-- Two-sided minimax bounds for every mask model of Corollary 3. -/
theorem corollary3_sampling {n m r : ℕ} {μ : ℝ} (d : Model)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) :
    corollary3Rate d n m r μ / 2^20 ≤ blindBudget d n m r μ (1/10) ∧
    blindBudget d n m r μ (1/10) ≤ 2^53 * corollary3Rate d n m r μ := by
  have h₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hₙ : (2 : ℝ) ≤ n := by exact_mod_cast hr.trans (hrm.trans hmn)
  have hₘ : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have cap : 0 ≤ (n : ℝ) * m := by positivity
  have scale : 0 ≤ μ * r * n := by positivity
  have cmp : corollary3Rate d n m r μ ≤ envelopeRate d n m r μ (1/10) ∧
      envelopeRate d n m r μ (1/10) ≤ 8 * corollary3Rate d n m r μ := by
    cases d with
    | bernoulli | successive =>
      simp only [corollary3Rate, envelopeRate, dimRate, Nat.cast_mul, ← mul_assoc]
      exact compare_capped_logs hₙ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by linarith) cap scale
    | joint | fixed =>
      simp only [corollary3Rate, envelopeRate, hiddenRate, Nat.cast_mul, ← mul_assoc]
      exact compare_capped_logs h₂ (by linarith) (by linarith) cap scale
    | deterministic =>
      simp only [corollary3Rate, envelopeRate, Nat.cast_mul]
      exact ⟨le_rfl, le_mul_of_one_le_left cap (by norm_num)⟩
  obtain ⟨lower, link, upper⟩ := envelope_classification d hr hrm hmn hμ
    (by norm_num : (0 : ℝ) < 1/10) le_rfl
  refine ⟨(div_le_div_of_nonneg_right cmp.1 (by norm_num)).trans lower, ?_⟩
  refine (link.trans upper).trans ?_
  calc
    _ ≤ 2^50 * (8 * corollary3Rate d n m r μ) :=
      mul_le_mul_of_nonneg_left cmp.2 (by norm_num)
    _ = 2^53 * corollary3Rate d n m r μ := by rw [← mul_assoc]; norm_num

end
end MatrixCompletion.Nonadaptive
