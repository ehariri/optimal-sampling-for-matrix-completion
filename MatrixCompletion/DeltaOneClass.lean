import MatrixCompletion.DeltaOneLower
import MatrixCompletion.DeltaList
import MatrixCompletion.DeltaOneUpper

/-! # Exact rank-one thresholds for fixed observation counts -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

variable {n m k : ℕ} {δ b : ℝ}

/-- A deterministic mask followed by uniform guessing among compatible
matrices attains the sign-count bound at every positive count up to n+m-1. -/
theorem one_count_plan (d : Model) (hm : 0 < m) (hmn : m ≤ n)
    (hk : 0 < k) (hle : k ≤ n+m-1) (hq : 1-δ ≤ bitSuccess (n+m-1) k) :
    Feasible d n m 1 δ k := by
  have target : 1-δ ≤ 1 / ((2^(n+m-1-k) : ℕ) : ℝ) := by
    rw [bitSuccess, if_neg hk.ne'] at hq
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine hq.trans ((min_le_right _ _).trans_eq ?_)
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.add_sub_of_le hle]
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨Ω,size,lists⟩ := one_list hm hmn hk hle hz
  have allowed := point_allowed d (hm.trans_le hmn) hm Ω
  rw [size] at allowed
  exact ⟨point Ω,point_law _,allowed,by rw [point_cost,size],
    list_solves Ω (by positivity) target lists⟩

/-- For constant-size designs and for deterministic masks, feasibility at
rank one is equivalent to meeting the sign-count bound at an affordable count. -/
theorem one_fixed_iff {d : Model} (hm : 0 < m) (hmn : m ≤ n)
    (hd : d = .fixed ∨ d = .successive ∨ d = .deterministic)
    (hp : 0 < δ) (hu : δ < 1) :
    Feasible d n m 1 δ b ↔ ∃ k : ℕ, (k:ℝ) ≤ b ∧ 1-δ ≤ bitSuccess (n+m-1) k := by
  refine ⟨one_fixed_lower hm hmn hd,?_⟩
  rintro ⟨j,hj,success⟩
  have jp : 0 < j := by
    by_contra! hz
    rw [bitSuccess,if_pos (Nat.eq_zero_of_le_zero hz)] at success
    exact (not_le.mpr (sub_pos.mpr hu)) success
  let h := n+m-1
  have ph : 0 < h := by dsimp [h]; omega
  have bound : 1-δ ≤ bitSuccess h (min j h) := by
    rcases le_total j h with short | long
    · rw [min_eq_left short]; exact success
    · rw [min_eq_right long, bitSuccess, if_neg ph.ne', div_self (by positivity), min_self]
      exact sub_le_self _ hp.le
  have cost : (↑(min j h):ℝ) ≤ b := (Nat.cast_le.mpr (min_le_left _ _)).trans hj
  obtain ⟨k,plan⟩ := one_count_plan d hm hmn (lt_min jp ph) (min_le_right j h) bound
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨w,hw,allowed,cap,ok⟩ := plan z hz
  exact ⟨w,hw,allowed,cap.trans cost,ok⟩

end MatrixCompletion.Nonadaptive
