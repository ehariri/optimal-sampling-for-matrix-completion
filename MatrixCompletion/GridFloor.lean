import MatrixCompletion.GridSmall
import MatrixCompletion.GridTall
import MatrixCompletion.CutFixed
import MatrixCompletion.NARows

/-! # A fixed observation count for positive worst-case success

The small ranks use independent rotations. At higher ranks the triangular
core bound pays for recording the common Gram matrix of the tall grid.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage
variable {n m r d : ℕ} {c b δ : ℝ}

/-- Every positive projection bound at rank at least two costs at least nr/8. -/
theorem projection_floor_eight (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hc : 0 < c) (bound : ProjectionBound n m r d c) :
    n*r ≤ 8*d := by
  rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | hr4
  · have h := projection_floor_two hrm hmn hc bound
    omega
  · have h := projection_floor_three hrm hmn hc bound
    omega
  · have up := Grid.square_upper hrm hmn hc bound
    have sq := Grid.square hrm hmn hc bound
    have eq : n-r+r=n := Nat.sub_add_cancel (hrm.trans hmn)
    have tall := Grid.tall hrm eq hc bound
    have four := Nat.mul_le_mul_right (n-r) hr4
    have size : n*r = r*(n-r)+r*r := by rw [← Nat.mul_add,eq,mul_comm]
    omega

theorem projection_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hc : 0 < c) (bound : ProjectionBound n m r d c) : n*r ≤ 32*d :=
  (projection_floor_eight hr hrm hmn hc bound).trans (by omega)

/-- The dimension floor for randomized masks of a common fixed size. -/
theorem fixed_floor_eight (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hu : δ < 1) (ok : Feasible .fixed n m r δ b) : (↑(n*r):ℝ)/8 ≤ b := by
  obtain ⟨k,plan⟩ := ok
  obtain ⟨F,_,valid⟩ := row_family (by omega : 0 < r) (hrm.trans hmn) hrm
  obtain ⟨x⟩ := F.inhabited
  obtain ⟨S,he,_⟩ := valid x
  obtain ⟨w,hw,hf,cap,_⟩ := plan _ ⟨_,S,he⟩
  change Fixed w k at hf
  rw [fixed_cost hw hf] at cap
  have fit : Feasible .fixed n m r δ (k:ℝ) := by
    refine ⟨k, fun z hz => ?_⟩
    obtain ⟨v,hv,fix,_,solves⟩ := plan z hz
    exact ⟨v,hv,fix,(fixed_cost hv fix).le,solves⟩
  have dim : n*r ≤ 8*k := by
    by_cases hk : k ≤ n*m
    · exact projection_floor_eight hr hrm hmn (sub_pos.mpr hu) (projection_of_fixed hk fit)
    · exact (Nat.mul_le_mul_left n hrm).trans (by omega)
  refine le_trans ?_ cap
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<8), mul_comm (k:ℝ)]
  exact_mod_cast dim

theorem fixed_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hu : δ < 1) (ok : Feasible .fixed n m r δ b) : (↑(n*r):ℝ)/32 ≤ b := by
  linarith only [fixed_floor_eight hr hrm hmn hu ok,Nat.cast_nonneg (α := ℝ) (n*r)]

end MatrixCompletion.Nonadaptive
