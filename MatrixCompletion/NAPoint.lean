import MatrixCompletion.NAModel

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical
variable {n m : ℕ}

theorem point_law (T : Sample n m) : IsLaw (point T) := by
  constructor
  · intro Ω; simp [point]; split <;> norm_num
  · simp [point]

theorem point_cost (T : Sample n m) : cost (point T) = (T.card:ℝ) := by
  simp [cost, point, ite_mul]

theorem chance_point (T : Sample n m) (E : Sample n m → Prop) :
    chance (point T) E = if E T then 1 else 0 := by
  unfold chance
  rw [sum_eq_single T]
  · simp [point]
  · intro Ω _ ne
    simp [point, ne]
  · simp

theorem point_independent (T : Sample n m) : Independent (point T) := by
  refine ⟨fun e => if e ∈ T then 0 else 1, fun e => by by_cases h : e ∈ T <;> simp [h],
    fun e => by by_cases h : e ∈ T <;> simp [h], ?_⟩
  intro B
  rw [chance_point]
  split_ifs with h
  · exact (prod_eq_one fun e he => if_neg (disjoint_left.mp h.symm he)).symm
  · obtain ⟨e,ht,hb⟩ := not_disjoint_iff.mp h
    symm
    apply prod_eq_zero hb
    simp [ht]

theorem fixed_cost {w : Weight n m} (hw : IsLaw w) {k : ℕ} (hk : Fixed w k) :
    cost w = (k:ℝ) := by
  calc
    _ = ∑ Ω, w Ω * k := by
      refine sum_congr rfl fun Ω _ => ?_
      by_cases h : w Ω = 0
      · simp [h]
      · rw [hk Ω h]
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

end
end MatrixCompletion.Nonadaptive
