import MatrixCompletion.FrExponentWeighted
import MatrixCompletion.FrExponentRect
import MatrixCompletion.BorFixed

/-! # Optimizing the radius and the rectangular family size -/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m d : ℕ} {Δ B C : ℝ}

theorem loss_nonneg {q x : ℝ} (hq : 0 < q)
    (h : ∀ N : ℕ, ∃ f : ℕ, N ≤ f ∧ q ≤ Real.exp (f*x)) : 0 ≤ x := by
  by_contra! bad
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log q / x)
  obtain ⟨f,hf,le⟩ := h N
  exact ((Real.log_le_iff_le_exp hq).mpr le).not_gt
    ((div_lt_iff_of_neg bad).mp (hN.trans_le (Nat.cast_le.mpr hf)))

theorem width (hd : 1 ≤ Δ) (hb : 1 ≤ B) : ∃ b : ℕ, rectGap b Δ B < 0 := by
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (B*(Δ+2)/Real.log 2))
  obtain ⟨hp,hh⟩ := max_lt_iff.mp hN
  refine ⟨N^2,?_⟩
  have lim : Real.log ((N:ℝ)^2+1) ≤ 2*N := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<N^2+1)
      (show (N:ℝ)^2+1 ≤ ((N:ℝ)+1)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_le_sub_one_of_pos (show (0:ℝ)<N+1 by positivity)]
  unfold rectGap
  rw [Nat.cast_pow,sub_neg]
  calc
    _ ≤ B*((Δ+2)*N) := mul_le_mul_of_nonneg_left (by nlinarith only [lim,hd,hp])
        (zero_le_one.trans hb)
    _ = B*(Δ+2)*N := by ring
    _ < _ := (mul_lt_mul_of_pos_right ((div_lt_iff₀ l).mp hh)
      (zero_lt_one.trans hp)).trans_eq (by ring)

def cube (n m : ℕ) := ((n:ℝ)+m)^((1:ℝ)/3)

theorem cube_one (hm : 2 ≤ m) : 1 ≤ cube n m :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n+m by omega)) (by norm_num)

theorem cube_power (n m : ℕ) : (cube n m)^3 = (n:ℝ)+m := by
  unfold cube
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem vertex_card (n m : ℕ) : Fintype.card (V n m) = n-2+(m-2) := by simp [V]

theorem dimension_size (hm : 2 ≤ m) (hmn : m ≤ n) :
    scoreDimension n m 2 ≤ n+m := by
  unfold scoreDimension
  omega

private theorem logs (hm : 2 ≤ m) {j : ℕ} (hj : j ≤ n+m) :
    Real.log (j:ℝ) ≤ 3 * cube n m := by
  by_cases z : j = 0
  · rw [z,Nat.cast_zero,Real.log_zero]
    have := cube_one (n:=n) hm
    linarith
  have eq := cube_power n m
  have high : (j:ℝ) ≤ (cube n m)^3 := eq.symm ▸ (by exact_mod_cast hj)
  have h := Real.log_le_log (by positivity) high
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_le_self (zero_le_one.trans (cube_one (n:=n) hm))]

def cubeCost (B C : ℝ) := 4 + (2*B*(C+3)+C) / Real.log 2

theorem cube_bound (hm : 2 ≤ m) (hmn : m ≤ n)
    (hb : 1 ≤ B) (hc : 1 ≤ C) (h : 0 ≤ gap n m d B C (C * cube n m)) :
    (scoreDimension n m 2:ℝ)-d ≤ cubeCost B C * cube n m := by
  let T := cube n m
  let v := Fintype.card (V n m)
  have tp : 1 ≤ T := cube_one hm
  have tp' := zero_lt_one.trans_le tp
  have cp := zero_lt_one.trans_le hc
  have bp := zero_lt_one.trans_le hb
  have size : (v:ℝ) ≤ T^3 := by
    rw [show T^3 = (n:ℝ)+m from cube_power n m]
    exact_mod_cast (show v ≤ n+m by unfold v; rw [vertex_card]; omega)
  have loss : C*v / (C*T)^2 ≤ C*T := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ C*T^3 := mul_le_mul_of_nonneg_left size cp.le
      _ = C*T*T^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp'.le
        (le_mul_of_one_le_left tp'.le hc) 2) (by positivity)
  have logn : Real.log ((↑(n-2):ℝ)+1) ≤ 3*T := by
    rw [← Nat.cast_add_one]
    exact logs hm (by omega)
  have logm : Real.log ((↑(m-2):ℝ)+1) ≤ 3*T := by
    rw [← Nat.cast_add_one]
    exact logs hm (by omega)
  have miss : (↑(v-d):ℝ)*Real.log 2 ≤ (2*B*(C+3)+C)*T := by
    unfold gap at h
    change 0 ≤ B*(C*T+_) + B*(C*T+_) + C*v/(C*T)^2 - (↑(v-d):ℝ)*_ at h
    linarith only [h,loss,mul_le_mul_of_nonneg_left logn bp.le,mul_le_mul_of_nonneg_left logm bp.le]

  have left : (scoreDimension n m 2:ℝ) ≤ (d:ℝ) + (↑(v-d):ℝ) + 4 := by
    exact_mod_cast (show scoreDimension n m 2 ≤ d+(v-d)+4 by
      have hi := dimension_size hm hmn
      unfold v
      rw [vertex_card]
      omega)
  have right := (le_div_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mpr miss
  change (scoreDimension n m 2:ℝ)-d ≤ cubeCost B C * T
  unfold cubeCost
  rw [add_mul,div_mul_eq_mul_div]
  linarith only [left,right,tp]

theorem short_bound (hm : 2 ≤ m) (hmn : m ≤ n)
    {b : ℕ} (missing : n-2 < d+b) :
    (scoreDimension n m 2:ℝ)-d ≤ ((b:ℝ)+3)*m := by
  have low : (scoreDimension n m 2:ℝ) ≤ (d:ℝ)+b+2+m := by
    have hi := dimension_size hm hmn
    exact_mod_cast (show scoreDimension n m 2 ≤ d+b+2+m by omega)
  have mp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  linarith only [low,mp,mul_le_mul_of_nonneg_left mp (Nat.cast_nonneg b (α:=ℝ))]

end
end MatrixCompletion.Nonadaptive.Frontier
