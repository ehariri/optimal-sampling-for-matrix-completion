import MatrixCompletion.FixFloor
import MatrixCompletion.FixAverage
import MatrixCompletion.FixSizes
import MatrixCompletion.FixRate
import MatrixCompletion.ImpLow

/-! # Three obstructions to fixed-size sampling

A continuous perturbation gives the dimension floor. A hidden column
support gives the term linear in success. Hiding both supports gives the
square-root term through the number of disjoint pairs of observations.
-/
namespace MatrixCompletion.Nonadaptive
variable {n m : ℕ} {α δ b : ℝ}

theorem BlindFeasible.to_joint (f : BlindFeasible .fixed n m 1 α δ b) :
    BlindFeasible .joint n m 1 α δ b := by
  obtain ⟨k,w,hw,_,bd,ok⟩ := f
  exact ⟨k,w,hw,trivial,bd,ok⟩

/-- A fixed budget must pay for simultaneous coverage of the two hidden
supports. The estimate is uniform in both the aspect ratio and the slack. -/
theorem fix_sqrt_lower (hm : 0 < m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 ≤ δ) (hu : δ < 1) (f : BlindFeasible .fixed n m 1 α δ b) :
    Real.sqrt ((1-δ)*((m:ℝ)*min α (n:ℝ))*((n:ℝ)*min α (m:ℝ))) ≤ 4*b := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with one|two
  · subst m
    have price : (n:ℝ) ≤ b := by simpa using fix_floor hm hmn ha hu f
    rw [Nat.cast_one,one_mul,min_eq_right ha.le,mul_one]
    have bound : (1-δ)*min α (n:ℝ) ≤ n := by
      have ap := zero_lt_one.trans ha
      exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd)).trans (min_le_right _ _)
    apply le_trans _ (show (n:ℝ) ≤ 4*b by linarith only [price,Nat.cast_nonneg (α:=ℝ) n])
    rw [Real.sqrt_le_iff,sq]
    exact ⟨Nat.cast_nonneg _,mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)⟩
  obtain ⟨k,w,hw,hk,bd,ok⟩ := f
  obtain ⟨pa,an,sa⟩ := fix_support_size (two.trans hmn) ha
  obtain ⟨pb,bm,sb⟩ := fix_support_size two ha
  have avg := fix_average (two.trans hmn) two ha hw (k:=k) hk ok pa pb an bm sa sb
  rw [fixed_cost hw hk] at bd
  exact (fix_cancel two hmn ha hu.le rfl rfl avg).trans
    (mul_le_mul_of_nonneg_left bd (by norm_num))

/-- All three obstructions hold at every positive success level. -/
theorem fix_low_lower (hm : 0 < m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 ≤ δ) (hu : δ < 1) (f : BlindFeasible .fixed n m 1 α δ b) :
    fixRate n m α δ / 4 ≤ b := by
  have floor : (n:ℝ) ≤ b :=
    (Nat.cast_le.mpr (show n ≤ n+m-1 by omega)).trans (fix_floor hm hmn ha hu f)
  have bp := (Nat.cast_nonneg n).trans floor
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm b]
  refine max_le (by linarith only [floor,bp]) (max_le ?_ (fix_sqrt_lower hm hmn ha hd hu f))
  linarith only [imp_low_lower hm hmn ha.le hu.le f.to_joint,bp]

end MatrixCompletion.Nonadaptive
