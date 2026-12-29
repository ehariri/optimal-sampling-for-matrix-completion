import MatrixCompletion.HigherDetAverage

/-! # Both terms in the deterministic rank-two lower bound -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

/-- In the rank-two deterministic rate the logarithm of reciprocal
success governs both the width and the number of hidden row signs. -/
def detTwoRate (n m : ℕ) (δ : ℝ) : ℝ :=
  let t := 1 - Real.log (1-δ)
  min (↑(n*m):ℝ) ((↑(n*m):ℝ)/t + n*(1+max 0 (Real.log (n/t))))

namespace HigherDet
variable {n m g h d k : ℕ} {δ b t : ℝ}

private theorem log_term (hn : 0 < n) (ng : n ≤ 3*g) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (av : (g:ℝ) * (1/4:ℝ)^d ≤ 2*t) :
    (n:ℝ)*(1 + max 0 (Real.log (n/t))) ≤ 27*(g:ℝ)*d := by
  have tp := zero_lt_one.trans_le ht
  have nr : (n:ℝ) ≤ 3*g := by exact_mod_cast ng
  have dr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ratio : (n:ℝ)/t ≤ 6*(4:ℝ)^d := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at av
    apply (div_le_iff₀ tp).mpr
    linarith only [nr,av]
  have lg := Real.log_le_log (by positivity : 0 < (n:ℝ)/t) ratio
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
  have bnd : 1 + max 0 (Real.log (n/t)) ≤ 9*(d:ℝ) := by
    have l6 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
    have l4 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α := ℝ) d)
    rw [← le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [lg,l6,l4,dr]
  exact (mul_le_mul nr bnd (by positivity) (by positivity)).trans_eq (by ring)

private theorem width_term (ng : n ≤ 3*g) (mh : m ≤ 3*h) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (width : ((h/d:ℕ):ℝ) ≤ 2*t) :
    (↑(n*m):ℝ)/t ≤ 27*(g:ℝ)*d := by
  have tp := zero_lt_one.trans_le ht
  have rem : h ≤ (h/d+1)*d := by
    rw [add_mul,one_mul,mul_comm (h/d) d]
    have := Nat.mod_add_div h d
    have := Nat.mod_lt h hd
    omega
  have bound : (h:ℝ) ≤ 3*t*d := by
    have r : (h:ℝ) ≤ (((h/d:ℕ):ℝ)+1)*d := by exact_mod_cast rem
    exact r.trans (mul_le_mul_of_nonneg_right (by linarith only [width,ht]) (by positivity))
  have sizes : (↑(n*m):ℝ) ≤ 3*(g:ℝ)*(3*h) := by exact_mod_cast Nat.mul_le_mul ng mh
  apply (div_le_iff₀ tp).mpr
  linarith only [sizes,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) g)]

theorem two_rate (hn : 0 < n) (ng : n ≤ 3*g) (mh : m ≤ 3*h)
    (hd : 1 ≤ d) (gd : g*d ≤ k) (hd0 : 0 ≤ δ) (hu : δ < 1)
    (width : ((h/d:ℕ):ℝ) ≤ 2*(1-Real.log (1-δ)))
    (av : 2*d ≤ h → (g:ℝ) * (1/4:ℝ)^d ≤ 2*(1-Real.log (1-δ))) :
    detTwoRate n m δ ≤ 64*k := by
  have ht : 1 ≤ 1-Real.log (1-δ) := by
    have lp := Real.log_nonpos (sub_pos.mpr hu).le (sub_le_self 1 hd0)
    linarith only [lp]
  have cost : (g:ℝ)*d ≤ k := by exact_mod_cast gd
  unfold detTwoRate
  by_cases short : 2*d ≤ h
  · apply min_le_of_right_le
    linarith only [log_term hn ng hd ht (av short),width_term ng mh hd ht width,cost,
      Nat.cast_nonneg (α := ℝ) k]
  apply min_le_of_left_le
  have bound : (↑(n*m):ℝ) ≤ 3*(g:ℝ)*(6*d) :=
    by exact_mod_cast Nat.mul_le_mul ng (show m ≤ 6*d by omega)
  linarith only [bound,cost,Nat.cast_nonneg (α := ℝ) k]

end HigherDet

open HigherDet
variable {n m : ℕ} {δ b : ℝ}

/-- Both the common missed rectangle and the hypergeometric obstruction
apply to the same deterministic mask on the same prescribed profile. -/
theorem det_two_lower (hm : 2 ≤ m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1)
    (feas : Feasible .deterministic n m 2 δ b) : detTwoRate n m δ / 64 ≤ b := by
  obtain ⟨g,S,hg,cs,_,hn⟩ := active (by decide : 0 < 2) (hm.trans hmn)
  obtain ⟨h,T,hh,ct,_,hm'⟩ := active (by decide : 0 < 2) hm
  obtain ⟨k,plan⟩ := feas
  obtain ⟨w,_,allow,cost,ok⟩ := plan _ (realized hg hh cs ct)
  obtain ⟨Ω,rfl⟩ := (show ∃ Ω, w = point Ω from allow)
  rw [point_cost] at cost
  have le : h ≤ g := by
    have tcap : T.card ≤ m := by simpa using card_le_univ T
    omega
  have floor := (two_floor hg hh cs ct hn hu ok).1
  obtain ⟨L,sub,size,light⟩ := choose_light hg cs Ω
  have width := width_bound hg hh le cs ct hu ok sub size light
  have av := fun short => average_bound hg hh short cs ct hu ok sub size light
  have result := two_rate (by omega : 0 < n) (by omega : n ≤ 3*g) (by omega : m ≤ 3*h)
    (Nat.div_pos floor hg) (Nat.mul_div_le Ω.card g) hd hu width av
  linarith only [result,cost]

/-- The deterministic rank-two minimax budget at every positive success. -/
theorem det_two_budget_lower (hm : 2 ≤ m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    detTwoRate n m δ / 64 ≤ budget .deterministic n m 2 δ := by
  have upper := full_feasible .deterministic (by omega : 0 < n) (by omega : 0 < m) 2 hd
  exact le_csInf ⟨_,upper⟩ (fun _ hx => det_two_lower hm hmn hd hu hx)

end
end MatrixCompletion.Nonadaptive
