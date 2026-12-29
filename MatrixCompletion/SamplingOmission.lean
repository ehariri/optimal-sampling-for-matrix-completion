import MatrixCompletion.SamplingIID

/-! # Converting a single-entry omission probability to a sample count -/

namespace MatrixCompletion.Sampling
open Finset

open private iid_subset from MatrixCompletion.SamplingIID in
/-- The event that all draws omit `x` is the subset test for its complement. -/
theorem iid_miss_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (m : ℕ) (x : α) :
    iidSuccess m (fun s => x ∉ s) = (1 - 1/(Fintype.card α:ℝ))^m := by
  have hN : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (fun s : Finset α => x ∉ s) = (fun s => s ∈ (univ.erase x).powerset) := by
    funext s
    simp [subset_erase]
  rw [h, iid_subset, card_erase_of_mem (mem_univ x), card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← div_pow, sub_div, div_self hN.ne']

theorem iid_count_lower {N m : ℕ} {t : ℝ} (hN : 2 ≤ N)
    (h : (1 - 1/(N:ℝ))^m ≤ Real.exp (-t)) : t*(N:ℝ)/2 ≤ m := by
  have h₂ : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hq : 0 < 1 - 1/(N:ℝ) := by field_simp; linarith
  have hinv : (1 - 1/(N:ℝ))⁻¹ ≤ 1 + 2/N := by
    rw [inv_le_iff_one_le_mul₀ hq]
    field_simp
    nlinarith
  have hlog : -2/(N:ℝ) ≤ Real.log (1 - 1/(N:ℝ)) := by
    rw [neg_div]
    linarith [Real.one_sub_inv_le_log_of_pos hq]
  have hh := Real.log_le_log (pow_pos hq m) h
  rw [Real.log_pow, Real.log_exp] at hh
  have hm := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)).trans hh
  field_simp at hm
  linarith

theorem iid_count_upper {N m : ℕ} {t : ℝ} (hN : 0 < N)
    (h : Real.exp (-t) ≤ (1 - 1/(N:ℝ))^m) : (m:ℝ) ≤ t*N := by
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq : 0 ≤ 1 - 1/(N:ℝ) := by field_simp; linarith
  have he : 1 - 1/(N:ℝ) ≤ Real.exp (-1/(N:ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1/(N:ℝ)))]
  have hm := h.trans (pow_le_pow_left₀ hq he m)
  rw [← Real.exp_nat_mul, Real.exp_le_exp] at hm
  field_simp at hm
  linarith

end MatrixCompletion.Sampling
