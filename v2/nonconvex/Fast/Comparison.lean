import Fast.ComparisonPowers
import Fast.Recovery

/-!
# Comparison on the actual matrix scale

The reference process has no independent observations. The induction uses
one coefficientwise recurrence with the actual mask. From the simultaneous
tree coefficient event and the filter expansion at real inputs we derive
the two quantitative comparison hypotheses `shrink` and `tail` of
`Fast.Recovery.Run.Event`. The forest estimate in `Fast.ComparisonPowers`
controls weighted powers on the same process.

Stage k in this file represents the paper's input at time t = k+1.
-/

open Fast.Recovery Fast.Transport Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Fast.Comparison

variable {n K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The upper-right block of a dilation is obtained by composing with an
inclusion on the right and a projection on the left. Only their contraction
properties are used, so no convention for the direct sum is required. -/
structure Block (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  left : E →L[ℝ] Row n
  right : Row n →L[ℝ] E
  left_norm : ‖left‖ ≤ 1
  right_norm : ‖right‖ ≤ 1

namespace Block

variable (b : Block n E)

/-- Extract the entries of the given block. -/
def extract : (E →L[ℝ] E) →ₗ[ℝ] Mat n where
  toFun A := WithLp.toLp 2 (fun ij =>
    b.left (A (b.right (EuclideanSpace.basisFun (Fin n) ℝ ij.2))) ij.1)
  map_add' A Z := by ext i; simp
  map_smul' c A := by ext i; simp

theorem extraction (A : E →L[ℝ] E) :
    action (b.extract A) = b.left.comp (A.comp b.right) := by
  apply ContinuousLinearMap.ext
  intro x
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← e.sum_repr x, map_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul, map_smul]
  congr 1
  ext i
  change ⟪row (b.extract A) i, e j⟫ = _
  rw [EuclideanSpace.inner_basisFun_real]
  rfl

theorem op_le (A : E →L[ℝ] E) : op (b.extract A) ≤ ‖A‖ := by
  rw [op, b.extraction]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) b.left_norm).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) b.right_norm)))

theorem frobenius_le (A : E →L[ℝ] E) : ‖b.extract A‖ ≤ (n:ℝ) * ‖A‖ := by
  have hr : rank (b.extract A) ≤ n := by
    simpa [rank, Row, Vec] using Submodule.finrank_le (rowSpace (b.extract A))
  have hs : Real.sqrt (rank (b.extract A)) ≤ (n:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  exact (Recovery.frobenius_le _).trans (mul_le_mul hs (b.op_le A) (norm_nonneg _) (by positivity))

theorem op_scaled {a : ℝ} (ha : 0 ≤ a) (A : E →L[ℝ] E) :
    op (a • b.extract A) ≤ a * ‖A‖ := by
  rw [← map_smul]
  apply (b.op_le _).trans_eq
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

end Block

/-- Degree cutoff in the paper. Any larger degree works as well. -/
def cutoff (n : ℕ) := ⌈100 * Real.log n / Real.log 2⌉₊

theorem cutoff_pow (hn : 1 ≤ n) (hk : cutoff n ≤ K) :
    (n:ℝ)^100 ≤ 2^K := by
  have h₁ : 100 * Real.log n / Real.log 2 ≤ (K:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (Real.log_pos (by norm_num))] at h₁
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  simpa only [Nat.cast_ofNat] using h₁

theorem cutoff_budget {C : ℝ} (hn : 4 ≤ n) (hc : C ≤ n) (hk : cutoff n ≤ K) :
    2 * n * (n:ℝ) * (3*C / 2^K) ≤ 1 / (n:ℝ)^70 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h₂ : 6 ≤ (n:ℝ)^27 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h 27]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply le_trans _ (cutoff_pow (by omega) hk)
  have he := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^72)
  have hf := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)^73)
  linarith only [he, hf]

variable [NeZero n] {η C α : ℝ} {d : Run n}

/-- Analysis objects only. The actual `Run` sees neither the polynomials
nor the unknown Taylor coefficients. -/
structure Process (n K : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : Block n E
  B : ℕ → Fin K → (E →L[ℝ] E)
  Q : ℕ → ∀ q : ℕ, (E →L[ℝ] E)[×q]→L[ℝ] (E →L[ℝ] E)

namespace Process
variable (s : Process n K E)

/-- Geometric and algebraic links to the physical comparison sequence,
together with the order-by-order Taylor bound. The mask sign is that of
`Recovery.perturbation`, i.e. the negative of the centered sampler.
The next coefficient at index i uses degree i of the composition,
which accounts for the extra formal x in front of the mask. -/
structure Expansion (d : Run n) (C α : ℝ) : Prop where
  positive : 0 < K
  zero : d.A 0 = 0
  input : ∀ k, d.u k = d.M + d.scale (k+1) • s.b.extract (atOne (s.B k))
  output : ∀ k, d.A (k+1) = d.F k (d.u k)
  first : ∀ i : Fin K, d.scale 1 • s.b.extract (s.B 0 i) =
    if i.val = 0 then -perturbation d.Ω d.p d.M else 0
  recursion : ∀ k (i : Fin K), s.b.extract (s.B (k+1) i) =
    (2:ℝ) • perturbation d.Ω d.p (s.b.extract (composed (s.Q k) (s.B k) i.val))
  weights : ∀ k, TermBound K C α (s.Q k)
  taylor : ∀ k, ∃ y : E →L[ℝ] E,
    d.F k (d.u k) - d.M = d.scale (k+1) • s.b.extract y ∧
    ‖y - full (s.Q k) K (atOne (s.B k))‖ ≤
      C^(K+2) * ((K+1).factorial : ℝ)^α * ‖atOne (s.B k)‖^(K+1)

/-- All stages on one mask, without conditioning on any earlier estimates. -/
def Trees (η : ℝ) : Prop := ∀ k, Coeff η (s.B k)

variable {s : Process n K E}

theorem scale_nonneg (d : Run n) (k : ℕ) : 0 ≤ d.scale k := by
  unfold Run.scale initial
  split <;> positivity

namespace Expansion

theorem shrink (h : s.Expansion d C α) (hc : Small η C α) (hb : s.Trees η)
    (k : ℕ) : op (d.u k - d.M) ≤ d.scale (k+1) / 200 := by
  have he : ‖atOne (s.B k)‖ ≤ 1/200 := by
    apply (atOne_le _).trans
    apply ((hb k).radius_le hc.η_nonneg (by linarith only [hc.η_le])).trans
    linarith only [hc.η_le]
  rw [h.input k, add_sub_cancel_left]
  exact (s.b.op_scaled (scale_nonneg d _) _).trans
    ((mul_le_mul_of_nonneg_left he (scale_nonneg d _)).trans_eq (by ring))

/-- There is no remainder at the first input. -/
theorem first_exact (h : s.Expansion d C α) : d.residual 0 = 0 := by
  have he : d.scale 1 • s.b.extract (atOne (s.B 0)) = -perturbation d.Ω d.p d.M := by
    rw [atOne, map_sum, Finset.smul_sum]
    simp_rw [h.first]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then -perturbation d.Ω d.p d.M else 0)]
    simp [h.positive]
  rw [Run.residual, h.zero, Run.data, correction_identity, h.input, he, zero_sub, map_neg, sub_self]

/-- Summation over the recovered output degrees keeps the terms below K.
The identity uses precisely one fixed linear mask. -/
theorem next_value (h : s.Expansion d C α) (k : ℕ) :
    s.b.extract (atOne (s.B (k+1))) =
      (2:ℝ) • perturbation d.Ω d.p (s.b.extract (retained (s.Q k) (s.B k))) := by
  rw [atOne, map_sum]
  simp_rw [h.recursion k]
  rw [← Finset.smul_sum, ← map_sum, ← map_sum, Fin.sum_univ_eq_sum_range
    (composed (s.Q k) (s.B k))]
  rfl

theorem residual_identity (h : s.Expansion d C α) (k : ℕ) {y : E →L[ℝ] E}
    (hy : d.F k (d.u k) - d.M = d.scale (k+1) • s.b.extract y) :
    d.residual (k+1) = d.scale (k+1) • perturbation d.Ω d.p
      (s.b.extract (y - retained (s.Q k) (s.B k))) := by
  rw [Run.residual, Run.data, correction_identity, h.output k, hy, h.input (k+1),
    h.next_value k, map_smul, add_sub_add_left_eq_sub, smul_smul, mul_comm (d.scale _) 2,
    ← d.half (k+1), map_sub, map_sub, smul_sub]

/-- Scale-free operator error in the real Taylor polynomial. -/
theorem normalized (h : s.Expansion d C α) (hc : Small η C α) (hb : s.Trees η) (k : ℕ) :
    ∃ y : E →L[ℝ] E, d.F k (d.u k) - d.M = d.scale (k+1) • s.b.extract y ∧
      ‖y - retained (s.Q k) (s.B k)‖ ≤ 3*C / 2^K := by
  obtain ⟨y, hy, hr⟩ := h.taylor k
  exact ⟨y, hy, response_error hc (hb k) (h.weights k) hr⟩

/-- Cost of changing norms, applying the mask, and halving the scale.
The two factors of n are upper bounds for the mask and the extraction,
respectively. Neither a condition number nor the number of scales enters. -/
theorem residual_bound (h : s.Expansion d C α) (hc : Small η C α) (hb : s.Trees η)
    (hp : 0 < d.p) (hp' : d.p ≤ 1) (hinv : 1 / d.p ≤ n) (k : ℕ) :
    ‖d.residual k‖ ≤ (2 * n * (n:ℝ) * (3*C / 2^K)) * d.scale (k+1) := by
  cases k with
  | zero =>
    rw [h.first_exact, norm_zero]
    have := hc.C_nonneg
    have := scale_nonneg d (0+1)
    exact mul_nonneg (by have := hc.C_nonneg; positivity) this
  | succ k =>
    obtain ⟨y, hy, he⟩ := h.normalized hc hb k
    let Z := y - retained (s.Q k) (s.B k)
    have hz := (s.b.frobenius_le Z).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))
    have hm := (perturbation_bound (Ω := d.Ω) hp hp' hinv (s.b.extract Z)).trans
      (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n))
    rw [h.residual_identity k hy, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (scale_nonneg d (k+1))]
    apply (mul_le_mul_of_nonneg_left hm (scale_nonneg d (k+1))).trans_eq
    rw [d.half (k+1)]
    ring

theorem residual_paper (h : s.Expansion d C α) (hc : Small η C α) (hb : s.Trees η)
    (hp : 0 < d.p) (hp' : d.p ≤ 1) (hinv : 1 / d.p ≤ n) (hn : 4 ≤ n)
    (hC : C ≤ n) (hk : cutoff n ≤ K) (k : ℕ) :
    ‖d.residual k‖ ≤ (1 / (n:ℝ)^70) * d.scale (k+1) :=
  (h.residual_bound hc hb hp hp' hinv k).trans
    (mul_le_mul_of_nonneg_right (cutoff_budget hn hC hk) (scale_nonneg d _))

/-- Exactly the `tail` hypothesis used in `Fast.Recovery.Run.Event`. -/
theorem tail (h : s.Expansion d C α) (hc : Small η C α) (hb : s.Trees η)
    (hp : 0 < d.p) (hp' : d.p ≤ 1) (hinv : 1 / d.p ≤ n) (hn : 4 ≤ n)
    (hC : C ≤ n) (hk : cutoff n ≤ K) (hρ : d.ρ = 1 / (n:ℝ)^20) (k : ℕ) :
    ‖d.residual k‖ ≤ d.ρ^2 * d.scale (k+1) := by
  apply (h.residual_paper hc hb hp hp' hinv hn hC hk k).trans
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg d _)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp₀ : (0:ℝ) < n := by linarith only [h₁]
  rw [hρ, div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide))

end Expansion

end Process

end Fast.Comparison
