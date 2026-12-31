import MatrixCompletion.Foundations

/-! # A lower bound for each factor in the probability of missing a block -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

/-- If the number of draws is at most one eighth of the unrounded
complement size, each successive avoidance factor is at least the
fourth power of the unrounded complement fraction. -/
theorem imp_factor {m k : ℕ} {α : ℝ} (hm : 0 < m) (ha : 1 ≤ α) (ham : α ≤ m)
    (hk : 8*(k:ℝ) ≤ m*(1-1/α)) :
    k ≤ m-⌈(m:ℝ)/α⌉₊ ∧ ∀ i : ℕ, i < k →
      (1-1/α)^4 * ((m:ℝ)-i) ≤ (m:ℝ)-i-(⌈(m:ℝ)/α⌉₊:ℝ) := by
  let γ := 1 - 1/α
  have hp : 0 < α := zero_lt_one.trans_le ha
  have g0 : 0 ≤ γ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using ha))
  have g1 : γ ≤ 1 := sub_le_self _ (by positivity)
  have one : 1 ≤ (m:ℝ)/α := (one_le_div hp).mpr ham
  have gap : (m:ℝ)/α = m - m*γ := by unfold γ; ring
  change 8*(k:ℝ) ≤ m*γ at hk
  have km : k ≤ m := by
    have h := mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (α:=ℝ) m)
    exact_mod_cast (show (k:ℝ) ≤ m by linarith only [h,hk,Nat.cast_nonneg (α:=ℝ) k])
  constructor
  · have fit : ⌈(m:ℝ)/α⌉₊ ≤ m-k := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub km]
      linarith only [hk,gap,Nat.cast_nonneg (α:=ℝ) k]
    omega
  intro i hi
  change γ^4 * ((m:ℝ)-i) ≤ _
  have ic : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  have round := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le
  by_cases small : γ ≤ 3/4
  · have cube := pow_le_pow_left₀ g0 small 3
    have scale := mul_le_mul_of_nonneg_right cube (show (0:ℝ) ≤ m*γ by positivity)
    linarith only [gap,round,scale,hk,ic,Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (pow_nonneg g0 4) (Nat.cast_nonneg (α:=ℝ) i)]
  have big : 3/4 ≤ γ := le_of_not_ge small
  have series : 16/7 ≤ 1 + γ + γ^2 + γ^3 := by
    linarith only [big,pow_le_pow_left₀ (by norm_num) big 2,pow_nonneg g0 3]
  have decay : (16/7)*(1-γ) ≤ 1-γ^4 := by
    linarith only [mul_le_mul_of_nonneg_right series (sub_nonneg.mpr g1)]
  have room : 7/8*(m:ℝ) ≤ (m:ℝ)-i := by
    linarith only [hk,ic,mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (α:=ℝ) m)]
  have mul := mul_le_mul decay room (by positivity) (sub_nonneg.mpr (pow_le_one₀ g0 g1))
  linarith only [gap,round,one,mul]

end MatrixCompletion.Nonadaptive
