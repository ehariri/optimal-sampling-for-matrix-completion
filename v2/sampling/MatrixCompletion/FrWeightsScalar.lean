import MatrixCompletion.FrUnitBase

/-! # A translated cutoff with quadratic loss under symmetric shifts

The enlarged cutoff is a finite positive combination of translates of
the original one. The total coefficient is exactly 1 + 40 ε².
-/
namespace MatrixCompletion.Nonadaptive.FrWeight
noncomputable section
open Finset Classical

def root (t : ℝ) : ℝ := max 0 (1-t^2)
def bump (t : ℝ) : ℝ := (root t)^2

theorem bump_zero : bump 0 = 1 := by norm_num [bump,root]

theorem bump_nn (t : ℝ) : 0 ≤ bump t := sq_nonneg _

theorem bump_cont : Continuous bump := by unfold bump root; fun_prop

theorem bump_off {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  have le := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) ht 2
  rw [sq_abs] at le
  rw [bump,root,max_eq_left (by linarith only [le] : 1-t^2 ≤ 0)]
  norm_num

def centre (j : Fin 5) : ℝ := j.val - (2:ℝ)

def coeff (ε : ℝ) (j : Fin 5) : ℝ :=
  (if j = 2 then 1 else 0) + 8*ε^2

def wide (ε t : ℝ) : ℝ := ∑ j, coeff ε j * bump (t-centre j)

theorem coeff_nn (ε : ℝ) (i : Fin 5) : 0 ≤ coeff ε i := by
  unfold coeff
  split <;> positivity

theorem wide_nn (ε t : ℝ) : 0 ≤ wide ε t :=
  sum_nonneg fun _ _ => mul_nonneg (coeff_nn _ _) (bump_nn _)

theorem total_coeff (ε : ℝ) : (∑ j, coeff ε j) = 1+40*ε^2 := by
  simp [coeff,sum_add_distrib]
  ring

theorem wide_off (ε : ℝ) {t : ℝ} (ht : 3 ≤ |t|) : wide ε t = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have bound : |centre j| ≤ 2 := by
    rw [abs_le,centre]
    have le : (j.val:ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 from by omega)
    constructor <;> linarith only [le,Nat.cast_nonneg (α:=ℝ) j.val]
  rw [bump_off (by linarith only [bound,ht,abs_sub_abs_le_abs_sub t (centre j)] :
    1 ≤ |t-centre j|),mul_zero]

private theorem close {t : ℝ} (ht : |t| ≤ 2) :
    ∃ j : Fin 5, |t-centre j| ≤ 1/2 := by
  rw [abs_le] at ht
  rcases le_total t (-3/2) with h|h
  · exact ⟨0,by norm_num [centre,abs_le]; constructor <;> linarith⟩
  rcases le_total t (-1/2) with h|h
  · exact ⟨1,by norm_num [centre,abs_le]; constructor <;> linarith⟩
  rcases le_total t (1/2) with h|h
  · exact ⟨2,by norm_num [centre,abs_le]; constructor <;> linarith⟩
  rcases le_total t (3/2) with h|h
  · exact ⟨3,by norm_num [centre,abs_le]; constructor <;> linarith⟩
  exact ⟨4,by norm_num [centre,abs_le]; constructor <;> linarith⟩

theorem wide_lower {t : ℝ} (ht : |t| ≤ 2) (ε : ℝ) :
    bump t + 4*ε^2 ≤ wide ε t := by
  obtain ⟨j,hj⟩ := close ht
  have bb : 1/2 ≤ bump (t-centre j) := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs] at sq
    have le : 3/4 ≤ root (t-centre j) :=
      le_trans (by linarith only [sq]) (le_max_right _ _)
    unfold bump
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) le 2]
  have sum := bb.trans (single_le_sum (f:=fun i => bump (t-centre i))
    (fun i _ => bump_nn _) (mem_univ j))
  have c : centre 2 = 0 := by norm_num [centre]
  simp only [wide,coeff,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,c,sub_zero,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left sum (sq_nonneg ε)]

private theorem root_estimate {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) :
    bump t ≤ root (t+s) * root (t-s) + 4*s^2 := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,one_pow] at sq
  have lo := sub_nonneg.mpr sq
  have nn : 0 ≤ root (t+s) * root (t-s) :=
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have cost : (1-t^2)^2 ≤ (1-(t+s)^2)*(1-(t-s)^2) + 4*s^2 := by
    linarith only [mul_nonneg lo (sq_nonneg s), sq_nonneg (s^2)]
  rw [bump,root,max_eq_right lo]
  by_cases hp : 0 ≤ 1-(t+s)^2
  · refine cost.trans (add_le_add_right ?_ _)
    rw [show root (t+s) = 1-(t+s)^2 from max_eq_right hp]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp
  by_cases hm : 0 ≤ 1-(t-s)^2
  · refine cost.trans (add_le_add_right ?_ _)
    rw [show root (t-s) = 1-(t-s)^2 from max_eq_right hm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  have le : 1-t^2 ≤ s^2 := by linarith only [hp,hm]
  linarith only [nn,le,mul_nonneg lo (sq_nonneg t),sq_nonneg s]

theorem symmetric {ε t s : ℝ} (he : ε ≤ 1) (hs : |s| ≤ ε) :
    (bump t)^2 ≤ wide ε (t+s)*wide ε (t-s) := by
  by_cases ht : |t| ≤ 1
  case neg =>
    rw [bump_off (le_of_not_ge ht),zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (wide_nn _ _) (wide_nn _ _)
  have hp : |t+s| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ht,hs,he])
  have hm : |t-s| ≤ 2 := (abs_sub _ _).trans (by linarith only [ht,hs,he])
  have le := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at le
  let a := root (t+s)
  let b := root (t-s)
  have aux : bump t ≤ a*b + 4*ε^2 :=
    (root_estimate ht s).trans (add_le_add_left (show 4*s^2 ≤ 4*ε^2 by linarith only [le]) (a*b))
  refine (pow_le_pow_left₀ (bump_nn t) aux 2).trans ?_
  refine le_trans ?_ (mul_le_mul (wide_lower hp ε) (wide_lower hm ε)
    (add_nonneg (bump_nn _) (by positivity)) (wide_nn _ _))
  change (a*b+4*ε^2)^2 ≤ (a^2+4*ε^2)*(b^2+4*ε^2)
  linarith only [sq_nonneg (ε*(a-b))]

end
end MatrixCompletion.Nonadaptive.FrWeight
