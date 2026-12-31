import MatrixCompletion.BorSlices
import MatrixCompletion.BorPatch
import MatrixCompletion.BorConstant
import MatrixCompletion.BorShortLower
import MatrixCompletion.BorUniqueCross

/-! # Dimension lower bound for arbitrary Borel decoders -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

open Module

def scoreDimension (n m r : ℕ) : ℕ := r*r+(r-1)*((n-r-1)+(m-r-1))

theorem scoreDimension_pos (n m : ℕ) (hr : 0 < r) : 0 < scoreDimension n m r :=
  (Nat.mul_pos hr hr).trans_le (Nat.le_add_right _ _)

theorem scoreDimension_le (hrm : r ≤ m) (hmn : m ≤ n) :
    scoreDimension n m r ≤ r*(n+m-r) := by
  have a := Nat.mul_le_mul (Nat.sub_le r 1)
    (Nat.add_le_add (Nat.sub_le (n-r) 1) (Nat.sub_le (m-r) 1))
  unfold scoreDimension
  refine (Nat.add_le_add_left a _).trans_eq ?_
  rw [← Nat.mul_add,show r+(n-r+(m-r))=n+m-r by omega]

theorem scoreDimension_half (hr : 2 ≤ r) (hrn : r ≤ n) :
    n*r ≤ 2*scoreDimension n m r := by
  by_cases h : n = r
  · subst n
    unfold scoreDimension
    omega
  have small := Nat.mul_le_mul_right (n-r-1) (show r ≤ 2*(r-1) by omega)
  have e : n*r = r*r + r + r*(n-r-1) := by
    rw [mul_comm,← Nat.mul_succ,← Nat.mul_add,show r.succ+(n-r-1) = n by omega]
  have a := Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  rw [Nat.mul_one] at a
  rw [Nat.mul_assoc] at small
  rw [scoreDimension,Nat.mul_add (r-1)]
  omega

theorem bor_free (d : ℕ) : FreeCoordinates d := by
  intro k F hk U ho hne hf
  obtain ⟨W,A,B,P,oa,na,ob,nb,src,tgt,_,_,e⟩ := bor_constant F
    (by simpa [PatchDomain] using hk) ho hne hf
  exact ⟨W,A,B,P,oa,na,ob,nb,src,tgt,e⟩

theorem bor_fixed_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    {q : ℝ} (hq : 0 < q) (ok : BorFixed n m r d q) :
    scoreDimension n m r ≤ d := by
  obtain ⟨z,U,ho,ne,X,inj,der,profile⟩ :=
    bor_patch (d := scoreDimension n m r) hr hrm hmn le_rfl
  exact patch_fixed_lower (bor_free _) ho ne X inj der profile hq ok

theorem bor_dim_factorial (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ok : BorFeasible n m r δ b) :
    (1-δ) * (scoreDimension n m r).factorial ≤ b^(scoreDimension n m r) := by
  let D := scoreDimension n m r
  have dp := scoreDimension_pos n m hr
  have dm : D ≤ n*m := (scoreDimension_le hrm hmn).trans
    ((bor_cross_size hrm hmn).trans (min_le_left _ _))
  have fac : 0 < (D.factorial:ℝ) := by positivity
  rw [← le_div_iff₀ fac]
  by_contra! lt
  exact (Nat.sub_lt dp one_pos).not_ge (bor_fixed_lower hr hrm hmn (sub_pos.mpr lt)
    ((bor_short_fallback dp ok).fixed ((Nat.sub_le D 1).trans dm)))

theorem bor_factorial_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (1-δ) * (scoreDimension n m r).factorial ≤
      borBudget n m r δ ^ scoreDimension n m r := by
  let D := scoreDimension n m r
  have dp := scoreDimension_pos n m hr
  obtain ⟨G⟩ := geometry hr hrm hmn
  have hz := flat_realized (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm)
    (G.family (Equiv.refl _))
  let L := (1-δ) * D.factorial
  have ln : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg _)
  have eq : (L ^ (D:ℝ)⁻¹) ^ D = L := Real.rpow_inv_natCast_pow ln dp.ne'
  have h : L ^ (D:ℝ)⁻¹ ≤ borBudget n m r δ := by
    refine le_csInf ⟨_,bor_full _ _ _ hd⟩ fun b ok =>
      le_of_pow_le_pow_left₀ dp.ne' (bor_nonneg hz ok) ?_
    exact eq.le.trans (bor_dim_factorial hr hrm hmn ok)
  exact eq.ge.trans (pow_le_pow_left₀ (Real.rpow_nonneg ln _) h D)

theorem bor_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (scoreDimension n m r / Real.exp 1) * (1-δ) ^ (scoreDimension n m r:ℝ)⁻¹
      ≤ borBudget n m r δ := by
  let D := scoreDimension n m r
  have dp := scoreDimension_pos n m hr
  obtain ⟨G⟩ := geometry hr hrm hmn
  have hz := flat_realized (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm)
    (G.family (Equiv.refl _))
  have nn : 0 ≤ borBudget n m r δ :=
    le_csInf ⟨_,bor_full _ _ _ hd⟩ fun _ ok => bor_nonneg hz ok
  apply le_of_pow_le_pow_left₀ dp.ne' nn
  rw [mul_pow,Real.rpow_inv_natCast_pow (sub_nonneg.mpr hu) dp.ne',mul_comm,div_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu))
    (bor_factorial_lower hr hrm hmn hd hu)
  rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (D.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp D (by positivity) D)

end
end MatrixCompletion.Nonadaptive
