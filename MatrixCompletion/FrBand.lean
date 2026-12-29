import MatrixCompletion.FrEntryUpLog

/-! # Uniform Borel bounds for a bounded ratio of effective to nominal rank -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real Finset Classical FrUpper

variable {n m r : ℕ} {α δ b : ℝ}

private theorem fr_blind_dimension (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hu : δ < 1) (ok : FrBlindBor n m r α δ b) :
    ((↑(r*(n+m-r)):ℝ)/exp 1)*(1-δ)^((1:ℝ)/↑(r*(n+m-r))) ≤ b := by
  obtain ⟨w,hw,ind,cst,β,fin,f,p,hp,_,law,A,good⟩ := ok
  have hit : 1-δ ≤ chance w (fun Ω => r*(n+m-r) ≤ Ω.card) := by
    rw [law]
    refine (fr_bor_record hr hrm hmn ha f p hp A (fun X S h => good X S h.1 h.2)).trans_eq ?_
    exact sum_congr rfl fun t _ => by by_cases h : r*(n+m-r) ≤ (f t).card <;> simp [h]
  obtain ⟨π₀,hπ₀,u,rfl⟩ := independent_iff.mp ind
  rw [bern_cost] at cst
  have pos := sum_nonneg (s:=univ) fun i _ => hπ₀ i
  have fac := (mul_le_mul_of_nonneg_right hit (Nat.cast_nonneg (α:=ℝ)
    (r*(n+m-r)).factorial)).trans
    ((bern_factorial π₀ hπ₀ u _).trans (pow_le_pow_left₀ pos cst _))
  have hs := sub_pos.mpr hu
  have nn := pos.trans cst
  let D := r*(n+m-r)
  have dp : 0 < D := Nat.mul_pos (by omega) (by omega)
  apply le_of_pow_le_pow_left₀ dp.ne' nn
  change ((D:ℝ)/Real.exp 1 * (1-δ) ^ ((1:ℝ)/(D:ℝ))) ^ D ≤ b^D
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow hs.le dp.ne',mul_comm,div_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) fac
  rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (D.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp D (by positivity) D)

private theorem fr_power {B R D q : ℝ} (rp : 0 < R) (hb : R ≤ B)
    (le : R ≤ D) (qp : 0 < q) (qu : q ≤ 1) :
    max (B*q^((1:ℝ)/R)) (R*((B*q^((1:ℝ)/R))/R)^(R/D)) ≤ B*q^((1:ℝ)/D) := by
  have dp := rp.trans_le le
  have bp := rp.trans_le hb
  refine max_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge qp qu
    (one_div_le_one_div_of_le rp le)) bp.le) ?_
  rw [mul_div_right_comm,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul qp.le,
    show (1:ℝ)/R*(R/D) = 1/D by field_simp, ←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (le_div_iff₀' rp).mp
    (rpow_le_self_of_one_le ((one_le_div rp).mpr hb) ((div_le_one dp).mpr le))

open private specialize FrUpper.rate_range from MatrixCompletion.FrEntryUpLog in
/-- For bounded B/R, both Borel budgets have order R times q^(1/d₀). -/
theorem fr_bor_band (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -log (1-δ)) :
    let d := (↑(r*(n+m-r)):ℝ)
    (d/exp 1)*(1-δ)^((1:ℝ)/d) ≤ frBlindBorBudget n m r α δ ∧
      frBlindBorBudget n m r α δ ≤ frBorBudget n m r α δ ∧
      frBorBudget n m r α δ ≤ 2^112 * (B n m r α * (1-δ)^((1:ℝ)/d)) := by
  intro d
  have rp : 0 < (r:ℝ)*n := lt_of_lt_of_le (by norm_num) (R_ge hr hrm hmn)
  have le : (r:ℝ)*n ≤ d := by unfold d; exact_mod_cast (dim_range r n m hrm hmn).1
  have u := (fr_entry_plans hr hrm hmn ha.le hd hu).2.2
  have spec := specialize hr hrm hmn ha u
  have bd : BddBelow {b | FrBlindBor n m r α δ b} :=
    ⟨_,fun b h => fr_blind_dimension hr hrm hmn ha hu h⟩
  refine ⟨le_csInf ⟨_,spec⟩ (fun b h => fr_blind_dimension hr hrm hmn ha hu h),
    le_csInf ⟨_,u⟩ (fun b h => csInf_le bd (specialize hr hrm hmn ha h)),?_⟩
  have up := (fr_bern_bounds (b:=frBorBudget n m r α δ) hr hrm hmn ha hd hu
    (Or.inr (Or.inr (Or.inr rfl)))).2
  have hi := (FrUpper.rate_range hr hrm hmn ha.le hu rare).2
  have cmp : W n m r α (1-δ) ≤ B n m r α * (1-δ)^((1:ℝ)/d) :=
    fr_power rp (B_ge hrm ha.le) le (sub_pos.mpr hu) (sub_le_self _ hd.le)
  linarith only [up,hi,cmp]

end
end MatrixCompletion.Nonadaptive
