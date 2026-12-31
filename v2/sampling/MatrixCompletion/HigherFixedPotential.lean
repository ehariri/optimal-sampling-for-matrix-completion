import MatrixCompletion.NAFrame

/-! # A finite-horizon bound for collecting all missing dimensions

With t draws left and d dimensions missing, the product below is a lower
bound on the chance of spanning. It only needs a probability at least d/R
of decreasing the missing dimension count by one at the next draw.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

private def fill (R t : ℝ) : ℝ := max 0 (1 - Real.exp (-t/R))

private def spanChance (R : ℝ) (t d : ℕ) : ℝ :=
  ∏ i ∈ range d, fill R ((t:ℝ)-i)

private theorem fill_nonneg (R t : ℝ) : 0 ≤ fill R t := le_max_left _ _

private theorem fill_le (R t : ℝ) : fill R t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (Real.exp_pos _).le)

private theorem spanChance_nonneg (R : ℝ) (t d : ℕ) :
    0 ≤ spanChance R t d := prod_nonneg fun _ _ => fill_nonneg _ _

private theorem spanChance_anti (R : ℝ) (t : ℕ) : Antitone (spanChance R t) := by
  refine antitone_nat_of_succ_le fun d => ?_
  unfold spanChance
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => fill_nonneg _ _) (fill_le _ _)

private theorem fill_step {R : ℝ} (hR : 0 < R) (t d : ℕ) :
    fill R (t+1) ≤ fill R ((t:ℝ)-d) + ((d:ℝ)+1)/R * (1-fill R ((t:ℝ)-d)) := by
  let a := fill R ((t:ℝ)-d)
  let p := ((d:ℝ)+1)/R
  have ap : 0 ≤ a := fill_nonneg _ _
  have pp : 0 ≤ p := by unfold p; positivity
  have top : a ≤ 1 := fill_le _ _
  apply max_le
  · exact add_nonneg ap (mul_nonneg pp (sub_nonneg.mpr top))
  have a1 : 1-a ≤ Real.exp (-((t:ℝ)-d)/R) := by
    have h : 1 - Real.exp (-((t:ℝ)-d)/R) ≤ a := le_max_right _ _
    linarith only [h]
  have p1 : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have both := mul_le_mul p1 a1 (sub_nonneg.mpr top) (Real.exp_pos _).le
  rw [← Real.exp_add, show -p + -((t:ℝ)-d)/R = -(t+1)/R by unfold p; ring] at both
  change 1 - _ ≤ a + p * (1-a)
  linarith only [both]

private theorem spanChance_step {R : ℝ} (hR : 0 < R) (t d : ℕ) :
    spanChance R (t+1) (d+1) ≤ spanChance R t (d+1) +
      ((d:ℝ)+1)/R * (spanChance R t d - spanChance R t (d+1)) := by
  have up : spanChance R (t+1) (d+1) = spanChance R t d * fill R (t+1) := by
    unfold spanChance
    rw [prod_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,add_sub_add_right_eq_sub]
  have down : spanChance R t (d+1) = spanChance R t d * fill R ((t:ℝ)-d) :=
    prod_range_succ _ _
  rw [up,down]
  exact (mul_le_mul_of_nonneg_left (fill_step hR t d) (spanChance_nonneg R t d)).trans_eq
    (by ring)

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {R : ℝ}
private theorem chance_next (hR : 0 < R) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (t d : ℕ) (D : ι → ℕ) (mono : ∀ i, D i ≤ d)
    (drop : (d:ℝ)/R ≤ ∑ i, if D i < d then p i else 0) :
    spanChance R (t+1) d ≤ ∑ i, p i * spanChance R t (D i) := by
  cases d with
  | zero =>
    have zd (i) : D i = 0 := Nat.eq_zero_of_le_zero (mono i)
    simp [zd,spanChance,sp]
  | succ d =>
    rw [Nat.cast_succ] at drop
    refine (spanChance_step hR t d).trans ?_
    let a := spanChance R t (d+1)
    let b := spanChance R t d
    have ab : a ≤ b := spanChance_anti R t (Nat.le_succ _)
    calc
      _ ≤ a + (∑ i, if D i < d+1 then p i else 0) * (b-a) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right drop (sub_nonneg.mpr ab))
      _ = ∑ i, (p i * a + (if D i < d+1 then p i else 0) * (b-a)) := by
        rw [sum_add_distrib,← sum_mul,sp,one_mul,← sum_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with h
        · rw [show p i * a + p i * (b-a) = p i * b by ring]
          exact mul_le_mul_of_nonneg_left (spanChance_anti R t (Nat.le_of_lt_succ h)) (hp i)
        rw [zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (spanChance_anti R t (mono i)) (hp i)

private theorem chance_expectation (hR : 0 < R) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (D : ∀ k : ℕ, (Fin k → ι) → ℕ) (r : ℕ)
    (init : ∀ x, D 0 x ≤ r)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x)
    (drop : ∀ k x, (D k x:ℝ)/R ≤ ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0)
    (k t : ℕ) :
    spanChance R (t+k) r ≤
      ∑ x : Fin k → ι, (∏ j, p (x j)) * spanChance R t (D k x) := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.add_zero,Fintype.sum_unique,Fin.prod_univ_zero,one_mul]
    exact spanChance_anti R t (init _)
  | succ k ih =>
    let e := Fin.consEquiv (n := k) (fun _ => ι)
    rw [show t+k.succ = t+1+k by omega,← e.sum_comp,Fintype.sum_prod_type,sum_comm]
    refine (ih (t+1)).trans (sum_le_sum fun x _ => ?_)
    have step := chance_next hR hp sp t (D k x) (fun i => D (k+1) (Fin.cons i x))
      (mono k x) (drop k x)
    refine (mul_le_mul_of_nonneg_left step (prod_nonneg fun _ _ => hp _)).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp [e,Fin.consEquiv]
    ring

/-- A nonincreasing integer deficiency starting below r reaches zero
with the displayed probability whenever a draw decreases it with
probability at least its present value divided by R. -/
theorem draw_cover (hR : 0 < R) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (D : ∀ k : ℕ, (Fin k → ι) → ℕ) (r : ℕ)
    (init : ∀ x, D 0 x ≤ r)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x)
    (drop : ∀ k x, (D k x:ℝ)/R ≤ ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0)
    (k : ℕ) :
    (max 0 (1 - Real.exp (-((k:ℝ)-r)/R)))^r ≤
      ∑ x : Fin k → ι, if D k x = 0 then ∏ j, p (x j) else 0 := by
  have lower : (max 0 (1 - Real.exp (-((k:ℝ)-r)/R)))^r ≤ spanChance R k r := by
    rw [show (max 0 (1 - Real.exp (-((k:ℝ)-r)/R)))^r =
       ∏ _i ∈ range r, fill R ((k:ℝ)-r) by simp [fill]]
    refine prod_le_prod (fun _ _ => fill_nonneg _ _) fun i hi =>
      max_le_max le_rfl (sub_le_sub_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (sub_le_sub_left ?_ _)) hR.le)) _)
    exact_mod_cast (mem_range.mp hi).le
  have bound := chance_expectation hR hp sp D r init mono drop k 0
  rw [zero_add] at bound
  refine (lower.trans bound).trans_eq (sum_congr rfl fun x _ => ?_)
  by_cases hx : D k x = 0
  · simp [hx,spanChance]
  have z : spanChance R 0 (D k x) = 0 := by
    apply prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hx))
    simp [fill]
  simp [hx,z]

end
end MatrixCompletion.Nonadaptive
