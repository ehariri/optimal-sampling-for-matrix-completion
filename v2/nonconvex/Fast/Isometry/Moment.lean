import Fast.Isometry.Contraction

/-!
# A dyadic moment at a variable RIP tolerance

Here the one-mask cumulant expansion from the original completion proof
is applied to degree one only. A larger moment than in the earlier
endpoint theorem yields the failure exponent with room for conditioning.
-/

open MatrixCompletion MatrixCompletion.LocalIsometryProof
open MatrixCompletion.Online MatrixCompletion.Online.Register
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace Fast.Isometry

variable {n r : ℕ} {M : Mat n n} {p μ δ : ℝ}

private theorem order_exists (hn : 2 ≤ n) :
    ∃ l : ℕ, 32 * Real.log (n:ℝ) ≤ (((2*2^l : ℕ)) : ℝ) ∧
      (((2*2^l : ℕ)) : ℝ) ≤ 64 * Real.log (2*n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  obtain ⟨t, ht, ht'⟩ := exists_nat_pow_near
    (show 1 ≤ 16 * Real.log n by linarith only [Real.log_two_gt_d9, hlog])
    (by norm_num : (1:ℝ) < 2)
  refine ⟨t+1, ?_, ?_⟩
  · push_cast
    linarith only [ht']
  · have h := Real.log_le_log (show (0:ℝ) < n by linarith) (show (n:ℝ) ≤ 2*n by linarith)
    push_cast
    rw [pow_succ]
    linarith only [h, ht]

private theorem decay (hn : 2 ≤ n) {s : ℕ} (hs : 32 * Real.log n ≤ (s:ℝ)) :
    ((n*n : ℕ):ℝ) * (1/4:ℝ)^s ≤ (n:ℝ)⁻¹ ^ 30 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have log4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hb : (1/4:ℝ)^s ≤ (n:ℝ)⁻¹ ^ 32 := by
    rw [show (1/4:ℝ)^s = Real.exp (-(s*Real.log 4)) by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow],
      inv_pow, ← Real.exp_log hn', ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    push_cast
    linarith only [hs, mul_le_mul_of_nonneg_left log4 (Nat.cast_nonneg (α := ℝ) s)]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (n*n))).trans_eq ?_
  rw [Nat.cast_mul, ← sq, inv_pow, inv_pow, show 32 = 30 + 2 by decide, pow_add]
  field_simp

private theorem width_bound (hn : 2 ≤ n) (hμ : 0 ≤ μ) (hp : 0 < p) (hd : 0 < δ)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p)
    {s : ℕ} (hs : (s:ℝ) ≤ 64 * Real.log (2*n)) :
    8*(s:ℝ)*((μ*r/n + μ*r/n)/p) ≤ (δ/4)^2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8))
    (show 0 ≤ (μ*r/n + μ*r/n)/p by positivity)).trans ?_
  field_simp at rate ⊢
  linarith only [rate]

/-- Moment bound on the concrete centered tangent error. Each occurrence
of an entry in a trace uses exactly the same Bernoulli variable. -/
theorem centered_moment (S : CompactSVD M r) (hμ : 0 ≤ μ) (inc : Incoherent S μ)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) (l : ℕ)
    (hw : 8*((2*2^l : ℕ):ℝ)*((μ*r/n + μ*r/n)/p) ≤ (δ/4)^2) :
    (∑ Ω, bernoulliWeight p Ω * ‖centeredSum S p Ω‖^(2*2^l)) ≤
      ((n*n : ℕ):ℝ) * (δ/4)^(2*2^l) := by
  let B (v : Fin 1 → Entry n n) := entryOuter S (v 0)
  have hB (Ω : Sample n n) : centeredSum S p Ω = matrixChaos p B id Ω := by
    simp only [centeredSum, matrixChaos, Fin.prod_univ_one, id_eq, B]
    exact ((Equiv.funUnique (Fin 1) (Entry n n)).sum_comp
      (fun e => prefixDraw p Ω e • entryOuter S e)).symm
  have width : 8 * ((2^l * (2*1) : ℕ) : ℝ) * ((μ*r/n + μ*r/n)/p) ≤ (δ/4)^2 := by
    rwa [mul_one, mul_comm (2^l : ℕ)]
  have ht := chaos_trace_moment p (μ*r/n+μ*r/n) (δ/4) ((n*n : ℕ):ℝ)
    hp hp' (by positivity) (by positivity) (by linarith only [hd']) (by positivity)
    (2^l) width B id (DirectMoment.endpoint_cycle_contraction S hμ inc (2^l))
  rw [mul_one, mul_comm (2^l : ℕ)] at ht
  simp_rw [hB]
  exact (Finset.sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
    (norm_pow_le_trace (matrixChaos p B id Ω) l) (bernoulliWeight_nonneg hp.le hp' Ω)).trans ht

/-- The ambient matrix operator formulation, before passage to the
quadratic RIP on the Euclidean space of pairs of indices. -/
theorem centered_failure (S : CompactSVD M r) (hn : 2 ≤ n) (hμ : 0 ≤ μ)
    (inc : Incoherent S μ) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p) :
    eventProbability p (fun Ω => ¬OperatorNormLE (centeredSum S p Ω) δ) ≤ (n:ℝ)⁻¹ ^ 30 := by
  obtain ⟨l, lo, hi⟩ := order_exists hn
  have hm := centered_moment S hμ inc hp hp' hd hd' l (width_bound hn hμ hp hd rate hi)
  refine tail_of_moment hp.le hp' hd (s:=2*2^l)
    (fun Ω => norm_nonneg (centeredSum S p Ω))
    (fun Ω h => le_of_not_ge fun hh => h ((operatorNormLE_iff_l2_norm ..).mpr hh)) (hm.trans ?_)
  rw [show δ/4 = (1/4)*δ by ring, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decay hn lo) (by positivity)

end Fast.Isometry
