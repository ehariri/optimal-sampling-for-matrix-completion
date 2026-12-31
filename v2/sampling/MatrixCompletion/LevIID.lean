import MatrixCompletion.RectBase

/-! # Weighted independent draws and disjoint omission events

The record retains order and multiplicities. Each draw has the same law p,
which may assign zero mass to some entries.
-/

namespace MatrixCompletion.Leverage
noncomputable section
open Finset Classical

variable {n m : ℕ}

/-- Total mass of all ordered records of length k. -/
theorem iid_total (k : ℕ) (p : Entry n m → ℝ) (hs : ∑ e, p e = 1) :
    (∑ x : Fin k → Entry n m, ∏ t, p (x t)) = 1 := by
  rw [← Fintype.sum_pow, hs, one_pow]

/-- Restrict each draw to the complement of B, then expand the kth power. -/
theorem iid_miss (k : ℕ) (p : Entry n m → ℝ) (hs : ∑ e, p e = 1) (B : Sample n m) :
    (∑ x : Fin k → Entry n m, if Disjoint (univ.image x) B then ∏ t, p (x t) else 0) =
      (1 - ∑ e ∈ B, p e)^k := by
  let q (e : Entry n m) := if e ∉ B then p e else 0
  have hq : ∑ e, q e = 1 - ∑ e ∈ B, p e := by
    have split := sum_filter_add_sum_filter_not univ (fun e => e ∈ B) p
    rw [filter_mem_eq_inter, univ_inter, hs] at split
    unfold q
    rw [← sum_filter]
    exact eq_sub_of_add_eq' split
  rw [← hq, Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact prod_congr rfl fun t ht =>
      (if_pos (show x t ∉ B from disjoint_left.mp h (mem_image_of_mem x ht))).symm
  · rw [disjoint_left] at h
    push_neg at h
    obtain ⟨e,he,hB⟩ := h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact (prod_eq_zero ht (show q (x t) = 0 from if_neg (not_not.mpr hB))).symm

/-- The exact mass of the joint omission event is determined by the union. -/
theorem iid_joint_miss (k : ℕ) (p : Entry n m → ℝ) (hs : ∑ e, p e = 1)
    (B C : Sample n m) (ds : Disjoint B C) :
    (∑ x : Fin k → Entry n m, if Disjoint (univ.image x) B ∧ Disjoint (univ.image x) C
      then ∏ t, p (x t) else 0) = (1 - ((∑ e ∈ B, p e) + ∑ e ∈ C, p e))^k := by
  simp_rw [← disjoint_union_right]
  rw [iid_miss k p hs, sum_union ds]

/-- Missing two disjoint sets of entries is negatively correlated. -/
theorem iid_miss_neg_corr (k : ℕ) (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hs : ∑ e, p e = 1) (B C : Sample n m) (ds : Disjoint B C) :
    (∑ x : Fin k → Entry n m, if Disjoint (univ.image x) B ∧ Disjoint (univ.image x) C
      then ∏ t, p (x t) else 0) ≤ (1 - ∑ e ∈ B, p e)^k * (1 - ∑ e ∈ C, p e)^k := by
  rw [iid_joint_miss k p hs B C ds, ← mul_pow]
  apply pow_le_pow_left₀
  · rw [← sum_union ds]
    exact sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
      hp e).trans hs.le)
  · have nn (S : Sample n m) : 0 ≤ ∑ e ∈ S, p e := sum_nonneg fun e _ => hp e
    linarith only [mul_nonneg (nn B) (nn C)]

end
end MatrixCompletion.Leverage
