import MatrixCompletion.FrExponentNear
import MatrixCompletion.HigherClassification

/-! # Uniform rank-two exponent ratio and rare Bernoulli window

The arithmetic premise is a single field-tower existence statement.
The comparison concerns arbitrary pointwise decoding at the lower endpoint.
-/
namespace MatrixCompletion.Nonadaptive
open Frontier

private theorem fr_power_shift {q d D C S u : ℝ}
    (hq : 0 < q) (hd : 0 < d) (du : d ≤ D) (cu : 0 ≤ C) (up : 0 < u)
    (s0 : 0 ≤ S) (floor : S ≤ 8*d) (gap : D-d ≤ C*u)
    (endpt : -Real.log q ≤ S^2/u) :
    Real.exp (-(64*C)) * q^(D⁻¹) ≤ q^(d⁻¹) := by
  have dp := hd.trans_le du
  have base : S^2 ≤ 64*d*D := by
    have l := pow_le_pow_left₀ s0 floor 2
    linarith only [l,mul_le_mul_of_nonneg_left du hd.le]
  have loss : -Real.log q * (D-d) ≤ 64*C*d*D := by
    refine le_trans (mul_le_mul endpt gap (sub_nonneg.mpr du) (by positivity)) ?_
    rw [show S^2/u*(C*u) = C*S^2 by field_simp]
    linarith only [mul_le_mul_of_nonneg_left base cu]
  rw [Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hq,← Real.exp_add,Real.exp_le_exp,
    ← div_eq_mul_inv,← div_eq_mul_inv]
  field_simp
  linarith only [loss]

private theorem fr_factorial {d : ℕ} {q K : ℝ} (hq : 0 < q) (dp : 0 < d)
    (kn : 0 ≤ K) (power : q*(d.factorial:ℝ) ≤ K^d) :
    ((d:ℝ)/Real.exp 1)*q^((d:ℝ)⁻¹) ≤ K := by
  apply le_of_pow_le_pow_left₀ dp.ne' kn
  rw [mul_pow,Real.rpow_inv_natCast_pow hq.le dp.ne',mul_comm,div_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hq.le) power
  rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp d (Nat.cast_nonneg _) d)

/-- Sharp mean budget, uniformly in dimensions and success level in the
indicated interval. The output law may depend pointwise on the data. -/
theorem fr_window (tower : FrUnit.Tower) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} {δ : ℝ}, 2 ≤ m → m ≤ n → 0 ≤ δ → δ < 1 →
      2*(n:ℝ) ≤ -Real.log (1-δ) →
      -Real.log (1-δ) ≤ ((n:ℝ)+m)^2 / min (m:ℝ) (((n:ℝ)+m)^((1:ℝ)/3)) →
      let scale := (2*(n:ℝ)) * (1-δ)^((scoreDimension n m 2 : ℝ)⁻¹)
      c * scale ≤ budget .bernoulli n m 2 δ ∧
      budget .bernoulli n m 2 δ ≤ 4096 * Real.exp 34 * scale := by
  obtain ⟨C,hC,near⟩ := fr_exponent tower
  refine ⟨Real.exp (-(64*C)) / (8*Real.exp 1),by positivity,?_⟩
  intro n m δ hm hmn hd hu rare endpoint
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have q := sub_pos.mpr hu
  obtain ⟨d,dp,_,first,_,_,power⟩ := bern_power (by decide) hm hmn
  have floor := (pointwise_degree (by decide) hm hmn first).2.2 le_rfl
  have bound : 2*(n:ℝ) ≤ 8*d := by exact_mod_cast (show 2*n ≤ 8*d by omega)
  obtain ⟨nonneg,lim⟩ := near hm hmn first
  have good := fr_power_shift q (by positivity : (0:ℝ) < d)
    (sub_nonneg.mp nonneg) (zero_le_one.trans hC) (by positivity) (by positivity)
    (by exact_mod_cast (show n+m ≤ 8*d by omega)) lim endpoint
  have zero : 0 ≤ budget .bernoulli n m 2 δ :=
    le_trans (by positivity) (higher_log_lower (by decide) hm hmn hd hu)
  have size : (2*(n:ℝ))/(8*Real.exp 1) ≤ (d:ℝ)/Real.exp 1 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right bound (Real.exp_pos 1).le]
  constructor
  · refine le_trans ?_ (fr_factorial q dp zero (power δ hd hu.le).1)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul size good (by positivity) (by positivity))
  obtain ⟨cmp,_,up⟩ := bor_rare (by decide) hm hmn hd hu (by simpa using rare)
  exact (cmp.trans up).trans_eq (by dsimp; ring)

/-- Asymptotic equality uniformly over every shorter dimension. -/
theorem fr_exponent_ratio (tower : FrUnit.Tower) {ε : ℝ} (hp : 0 < ε) :
    ∃ N : ℕ, ∀ {n m d : ℕ}, N ≤ n → 2 ≤ m → m ≤ n → FirstPositive n m 2 d →
      |(d:ℝ)/scoreDimension n m 2 - 1| < ε := by
  obtain ⟨C,hC,near⟩ := fr_exponent tower
  obtain ⟨N,hN⟩ := exists_nat_gt ((8*C/ε)^3)
  refine ⟨N,?_⟩
  intro n m d hn hm hmn first
  obtain ⟨nonneg,lim⟩ := near hm hmn first
  have floor := (pointwise_degree (by decide) hm hmn first).2.2 le_rfl
  let T := cube n m
  have tp : 1 ≤ T := cube_one hm
  have tp' := zero_lt_one.trans_le tp
  have big : 8*C/ε < T := by
    by_contra! low
    have h := (pow_le_pow_left₀ tp'.le low 3).trans_lt hN
    rw [show T^3 = (n:ℝ)+m from cube_power n m] at h
    linarith only [h,(show (N:ℝ) ≤ n by exact_mod_cast hn),Nat.cast_nonneg m (α:=ℝ)]
  have size : T^2 ≤ 8*(d:ℝ) := by
    refine (pow_le_pow_right₀ tp (by decide : 2 ≤ 3)).trans ?_
    rw [show T^3 = (n:ℝ)+m from cube_power n m]
    exact_mod_cast (show n+m ≤ 8*d by omega)
  have high : (scoreDimension n m 2:ℝ)-d < ε*scoreDimension n m 2 := by
    have small : C*T < ε*d := by
      linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp big) tp',
        mul_le_mul_of_nonneg_left size hp.le]
    exact (lim.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hC))).trans_lt
      (small.trans_le (mul_le_mul_of_nonneg_left (sub_nonneg.mp nonneg) hp.le))
  have dp : 0 < (scoreDimension n m 2:ℝ) := by
    exact_mod_cast scoreDimension_pos n m (show 0 < 2 by decide)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one dp).mpr (sub_nonneg.mp nonneg))),neg_sub]
  rw [sub_lt_comm,lt_div_iff₀ dp]
  linarith only [high]

end MatrixCompletion.Nonadaptive
