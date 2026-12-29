import MatrixCompletion.ImpRandom
import MatrixCompletion.ImpDet

/-! # The geometric miss probability and the deterministic cap -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {m n k : ℕ} {α δ : ℝ}

/-- The high-confidence rate per long-side coordinate. -/
def impWidth (m : ℕ) (α δ : ℝ) : ℝ :=
  if α = 1 then 1 else
    1 + min (m*(1-1/α)) (Real.log (2/δ) / (-Real.log (1-1/α)))

theorem imp_gamma (ha : 1 < α) :
    0 < 1-1/α ∧ 1-1/α < 1 ∧ 0 < -Real.log (1-1/α) := by
  have ap : 0 < α := by linarith
  have hp : 0 < 1-1/α := sub_pos.mpr ((div_lt_one ap).mpr ha)
  have hu : 1-1/α < 1 := sub_lt_self _ (by positivity)
  exact ⟨hp,hu,neg_pos.mpr (Real.log_neg hp hu)⟩

theorem imp_width_cap (m : ℕ) (α δ : ℝ) :
    impWidth m α δ ≤ 1 + m*(1-1/α) := by
  unfold impWidth
  split
  · subst α; simp
  · gcongr; exact min_le_left _ _

theorem imp_width_pos (m : ℕ) (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    0 < impWidth m α δ := by
  unfold impWidth
  split
  · exact one_pos
  next hn =>
    obtain ⟨gp,_,lg⟩ := imp_gamma (lt_of_le_of_ne ha (Ne.symm hn))
    have lp := Real.log_pos ((one_lt_div hd).mpr (show δ < 2 by linarith))
    positivity

private theorem draw_count (ha : 1 < α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ k : ℕ, 0 < k ∧ 2*(1-1/α)^k ≤ δ ∧
      (k:ℝ) ≤ 1 + Real.log (2/δ) / (-Real.log (1-1/α)) := by
  obtain ⟨gp,_,lg⟩ := imp_gamma ha
  let v := Real.log (2/δ) / (-Real.log (1-1/α))
  have lp := Real.log_pos ((one_lt_div hd).mpr (show δ < 2 by linarith))
  have vp : 0 < v := div_pos lp lg
  let k := ⌈v⌉₊
  refine ⟨k,Nat.ceil_pos.mpr vp,?_,?_⟩
  · have h := (div_le_iff₀ lg).mp (show v ≤ (k:ℝ) from Nat.le_ceil v)
    have l : Real.log ((1-1/α)^k) ≤ Real.log (δ/2) := by
      rw [Real.log_pow, Real.log_div hd.ne' (by norm_num)]
      rw [Real.log_div (by norm_num) hd.ne'] at h
      linarith only [h]
    have e := (Real.log_le_log_iff (by positivity) (by positivity)).mp l
    linarith only [e]
  · change (k:ℝ) ≤ 1 + v
    rw [add_comm]
    exact (Nat.ceil_lt_add_one vp.le).le

/-- A small miss probability implies enough trials at the geometric scale. -/
theorem imp_width_need (m : ℕ) (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (h : ((1-1/α)^4)^k ≤ 2*δ) : impWidth m α δ ≤ 9*(k:ℝ) := by
  have kp : 0 < k := by
    by_contra! he
    rw [show k = 0 by omega,pow_zero] at h
    linarith only [h,hu]
  have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
  rcases ha.eq_or_lt with ha|ha
  · rw [impWidth,if_pos ha.symm]
    linarith only [kp']
  obtain ⟨gp,_,lg⟩ := imp_gamma ha
  have sq : (((1-1/α)^4)^k)^2 ≤ δ/2 := by
    refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
    nlinarith only [hd, mul_le_mul_of_nonneg_right hu hd.le]
  have hlog := Real.log_le_log (by positivity) sq
  rw [Real.log_pow,Real.log_pow,Real.log_pow,Real.log_div hd.ne' (by norm_num)] at hlog
  have count : Real.log (2/δ) / (-Real.log (1-1/α)) ≤ 8*(k:ℝ) := by
    rw [div_le_iff₀ lg, Real.log_div (by norm_num) hd.ne']
    norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hlog]
  rw [impWidth,if_neg ha.ne']
  linarith only [kp',count, min_le_right ((m:ℝ)*(1-1/α))
    (Real.log (2/δ) / (-Real.log (1-1/α)))]

/-- Use the cheaper of a forced pivot and a random cross. -/
theorem imp_high_upper (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ b, EnvelopeFeasible .joint n m 1 α δ b ∧ b ≤ 4*n*impWidth m α δ := by
  have det := imp_det hm hmn ha hd.le
  rcases ha.eq_or_lt with ha|ha
  · refine ⟨_,det,?_⟩
    simp [impWidth,← ha]
  rw [impWidth,if_neg ha.ne']
  rcases le_total ((m:ℝ)*(1-1/α)) (Real.log (2/δ) / (-Real.log (1-1/α))) with he|he
  · rw [min_eq_left he]
    exact ⟨_,det,le_rfl⟩
  rw [min_eq_right he]
  obtain ⟨k,hk,tail,bd⟩ := draw_count ha hd hu
  refine ⟨_,imp_random hm hmn ha.le hk tail,?_⟩
  linarith only [mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α:=ℝ) n),
    show 0 ≤ (n:ℝ)*k by positivity]

end
end MatrixCompletion.Nonadaptive
