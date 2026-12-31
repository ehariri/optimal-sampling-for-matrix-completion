import MatrixCompletion.HigherEntryScalar
import MatrixCompletion.NAClassification

/-! # Choosing an entry sample count across confidence levels -/

namespace MatrixCompletion.Nonadaptive.HigherUpper
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r k : ℕ} {δ a : ℝ}

/-- For losses at most 16r, the usual high-confidence logarithm still has
the desired order. The same is true on the bounded set of dimensions n < 16. -/
theorem comparison (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (low : -Real.log (1-δ) ≤ 16*(r:ℝ) ∨ n < 16) :
    dimRate n m r (min δ (1/10)) ≤ 320 * higherEntryRate n r δ := by
  let L := -Real.log (1-δ)
  have hL : 0 < L := higher_loss_pos hd hu
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have rn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  let x := ((n:ℝ)+m) / min δ (1/10)
  let y := (r:ℝ)*n / L
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have bound : x ≤ 320 ∨ x ≤ 320*y := by
    rcases le_total δ (1/10) with le|ge
    · right
      have h : L ≤ 2*δ := by
        have lg := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hu))
        rw [Real.log_inv] at lg
        refine lg.trans ?_
        rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hu)]
        nlinarith only [hd,le]
      unfold x y
      rw [min_eq_left le, ← mul_div_assoc, div_le_div_iff₀ hd hL]
      have dom : ((n:ℝ)+m) * L ≤ (2*n)*(2*δ) :=
        mul_le_mul (by linarith only [mn]) h hL.le (by positivity)
      refine dom.trans ?_
      have nr := mul_le_mul_of_nonneg_right rn (by positivity : 0 ≤ (n:ℝ)*δ)
      linarith only [nr, show 0 ≤ (n:ℝ)*δ by positivity]
    · unfold x
      rw [min_eq_right ge]
      rcases low with small|small
      · right
        unfold y
        rw [← mul_div_assoc, le_div_iff₀ hL]
        have dom : ((n:ℝ)+m) / (1/10) * L ≤ (20*n)*(16*r) :=
          mul_le_mul (by linarith only [mn]) small hL.le (by positivity)
        linarith only [dom]
      · left
        have : (n:ℝ) < 16 := by exact_mod_cast small
        linarith only [this,mn]
  have cmp : Real.log x ≤ 320*(1 + max 0 (Real.log y)) := by
    have lc := Real.log_le_sub_one_of_pos (show (0:ℝ)<320 by norm_num)
    have pos : 0 ≤ max 0 (Real.log y) := le_max_left _ _
    rcases bound with h|h
    · linarith only [Real.log_le_log hx h,lc,pos]
    · have lg := Real.log_le_log hx h
      rw [Real.log_mul (by norm_num) hy.ne'] at lg
      linarith only [lg,lc,pos,le_max_right (0:ℝ) (Real.log y)]
  unfold dimRate higherEntryRate
  rw [Nat.cast_mul, mul_left_comm (320:ℝ)]
  exact mul_le_mul_of_nonneg_left cmp (by positivity)

/-- A standard high-confidence plan suffices in this regime. -/
theorem small (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (low : -Real.log (1-δ) ≤ 16*(r:ℝ) ∨ n < 16) :
    (∃ k : ℕ, (k:ℝ) ∈ iidBudgets n m r δ ∧ (k:ℝ) ≤ 2^60 * higherEntryRate n r δ) ∧
    Feasible .bernoulli n m r δ (2^60 * higherEntryRate n r δ) := by
  let e := min δ (1/10)
  have he : 0 < e := lt_min hd (by norm_num)
  have hd' : e ≤ δ := min_le_left _ _
  have ht : e ≤ 1/10 := min_le_right _ _
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have cmp := comparison hr hrm hmn hd hu low
  have one := dimRate_one hr hrm hmn he ht
  have bound : 2^50 * dimRate n m r e ≤ 2^60 * higherEntryRate n r δ := by
    change dimRate n m r e ≤ 320 * higherEntryRate n r δ at cmp
    linarith only [cmp,one]
  constructor
  · let k := ⌈2^44 * dimRate n m r e⌉₊
    refine ⟨k,⟨k,rfl,productPlan hn hm r,nuclearDecoder n m k,fun X S => ?_⟩,?_⟩
    · exact (iid_upper hn hm hr hmn he ht (Nat.le_ceil _) S).trans hd'
    · have nn : 0 ≤ 2^44 * dimRate n m r e :=
        mul_nonneg (by positivity) (zero_le_one.trans one)
      exact (Nat.ceil_lt_add_one nn).le.trans
        (le_trans (by linarith only [one]) bound)
  · refine ⟨0,fun z hz => ?_⟩
    obtain ⟨w,law,ind,cost,ok⟩ := bern_upper z hz hr hrm hmn he ht
    refine ⟨w,law,ind,cost.trans ?_,nuclear_solves law ?_⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans bound
    · exact fun X S hs => (sub_le_sub_left hd' 1).trans (ok X S hs)

/-- Enough room to lose the short-record tail in the Poisson transfer. -/
theorem tail (ha : 2 ≤ a) (hk : a ≤ k) :
    Real.exp (-a) ≤ Real.exp (-a/2) - Real.exp (-9*(k:ℝ)) := by
  have two : (2:ℝ) ≤ Real.exp (a/2) := by linarith only [ha, Real.add_one_le_exp (a/2)]
  have left : Real.exp (-9*(k:ℝ)) ≤ Real.exp (-a) :=
    Real.exp_le_exp.mpr (by linarith only [ha,hk])
  have right := mul_le_mul_of_nonneg_right two (Real.exp_pos (-a)).le
  rw [← Real.exp_add,show a/2 + -a = -a/2 by ring] at right
  linarith only [left,right]

/-- Use the capped log-loss to choose the lengths of the two iid batches. -/
theorem batches (hr : 0 < r) (hn : 0 < n) (hd : 0 < δ) (hu : δ < 1)
    (eq : a = min (-Real.log (1-δ)) ((r:ℝ)*n)) :
    ∃ k : ℕ, 2*((r:ℝ)*n) * (8 + Real.log (((r:ℝ)*n)/a)) ≤ k ∧
      a ≤ ((k+k:ℕ):ℝ) ∧ 16*((k+k:ℕ):ℝ) ≤ 2^60 * higherEntryRate n r δ := by
  let L := -Real.log (1-δ)
  let R := (r:ℝ)*n
  have one : 1 ≤ R := by
    unfold R
    exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr hn)
  have hR : 0 < R := zero_lt_one.trans_le one
  have ha : 0 < a := eq.symm ▸ lt_min (higher_loss_pos hd hu) hR
  have ar : a ≤ R := eq.symm ▸ min_le_right _ _
  have lg : 0 ≤ Real.log (R/a) := Real.log_nonneg ((one_le_div ha).mpr ar)
  have le : Real.log (R/a) ≤ max 0 (Real.log (R/L)) := by
    rcases le_total L R with h|h
    · rw [show a = L from eq.trans (min_eq_left h)]
      exact le_max_right _ _
    · rw [show a = R from eq.trans (min_eq_right h),div_self hR.ne',Real.log_one]
      exact le_max_left _ _
  let u := 2*R * (8 + Real.log (R/a))
  have low : R ≤ u := by
    unfold u
    linarith only [mul_nonneg hR.le lg,hR]
  have hi : u ≤ 16 * higherEntryRate n r δ := by
    change 2*R * (8 + Real.log (R/a)) ≤ 16 * (R * (1 + max 0 (Real.log (R/L))))
    linarith only [mul_le_mul_of_nonneg_left le hR.le, mul_nonneg hR.le lg]
  refine ⟨⌈u⌉₊, Nat.le_ceil _, ?_, ?_⟩
  · rw [Nat.cast_add]
    linarith only [ar,low,hR, Nat.le_ceil u]
  · rw [Nat.cast_add]
    linarith only [hi,one,low,Nat.ceil_lt_add_one (hR.le.trans low)]

end
end MatrixCompletion.Nonadaptive.HigherUpper
