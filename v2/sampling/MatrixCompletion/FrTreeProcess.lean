import MatrixCompletion.Foundations

/-!
# Descent to an integer threshold in an iid record

The process is a function of the whole draw history and need not be
Markov. Only histories exactly at the next threshold require a bound
on the conditional probability of decreasing.
-/

namespace MatrixCompletion.Nonadaptive.FrUpper.Tree
noncomputable section
open Finset Classical

variable {ι : Type} [Fintype ι] {p : ι → ℝ}
    {D : ∀ k : ℕ, (Fin k → ι) → ℕ} {u : ℝ}

def reached (p : ι → ℝ) (D : ∀ k : ℕ, (Fin k → ι) → ℕ) (k t : ℕ) : ℝ :=
  ∑ x : Fin k → ι, if D k x ≤ t then ∏ j, p (x j) else 0

theorem reached_nonneg (hp : ∀ i, 0 ≤ p i) (D : ∀ k : ℕ, (Fin k → ι) → ℕ) (k t : ℕ) :
    0 ≤ reached p D k t :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => hp _) le_rfl

theorem reached_zero {t : ℕ} (p : ι → ℝ) (init : ∀ x, D 0 x ≤ t) :
    reached p D 0 t = 1 := by
  simp [reached,init]

theorem step (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x) (k t : ℕ)
    (drop : ∀ x, D k x = t+1 → u ≤ ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0) :
    (1-u) * reached p D k t + u * reached p D k (t+1) ≤ reached p D (k+1) t := by
  let e := Fin.consEquiv (n := k) (fun _ => ι)
  unfold reached
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let w := ∏ j, p (x j)
  have hw : 0 ≤ w := prod_nonneg fun _ _ => hp _
  have eq (i : ι) : (∏ j, p (e (i,x) j)) = p i * w := by
    rw [Fin.prod_univ_succ]
    simp [e, Fin.consEquiv, w]
  simp_rw [eq]
  by_cases low : D k x ≤ t
  · have all (i) : D (k+1) (e (i,x)) ≤ t := (mono k x i).trans low
    simp only [if_pos low, if_pos (low.trans (Nat.le_succ _)), if_pos (all _),← sum_mul,mass]
    unfold w
    exact le_of_eq (by ring)
  by_cases near : D k x ≤ t+1
  · have curr : D k x = t+1 := by omega
    have d := drop x curr
    rw [curr] at d
    simp only [if_neg low, if_pos near, mul_zero, zero_add]
    refine (mul_le_mul_of_nonneg_right d hw).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.lt_succ_iff,ite_mul,zero_mul]
    rfl
  simp only [if_neg low,if_neg near,mul_zero,zero_add]
  exact sum_nonneg fun i _ => ite_nonneg (mul_nonneg (hp i) hw) le_rfl

theorem time_mono (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x) (t : ℕ) :
    Monotone (fun k => reached p D k t) := by
  apply monotone_nat_of_le_succ
  intro k
  simpa only [sub_zero,one_mul,zero_mul,add_zero] using
    step hp mass mono k t (u := 0)
      (fun _ _ => sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl)

/-- Starting anywhere below t+1, L fresh draws give this probability of
being below t. The statement is averaged over the initial history. -/
theorem many (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x) (k t L : ℕ)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (drop : ∀ j x, D j x = t+1 → u ≤ ∑ i, if D (j+1) (Fin.cons i x) < D j x then p i else 0) :
    (1 - (1-u)^L) * reached p D k (t+1) ≤ reached p D (k+L) t := by
  induction L with
  | zero => simpa only [pow_zero,sub_self,zero_mul,Nat.add_zero] using reached_nonneg hp D k t
  | succ L ih =>
    have main := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu')
    have rest := mul_le_mul_of_nonneg_left (time_mono hp mass mono (t+1) (Nat.le_add_right k L)) hu
    rw [Nat.add_succ]
    refine le_trans ?_ (step hp mass mono (k+L) t (drop _))
    refine le_trans (le_of_eq ?_) (add_le_add main rest)
    rw [pow_succ]
    ring

/-- A lower bound tailored to a block of L trials at a single level. -/
theorem many_linear (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x) (k t L : ℕ)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (drop : ∀ j x, D j x = t+1 → u ≤ ∑ i, if D (j+1) (Fin.cons i x) < D j x then p i else 0) :
    (min ((L:ℝ)*u) 1 / 2) * reached p D k (t+1) ≤ reached p D (k+L) t := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (reached_nonneg hp D k (t+1)))
    (many hp mass mono k t L hu hu' drop)
  have h : (1-u)^L ≤ Real.exp (-((L:ℝ)*u)) := by
    rw [← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu') (by linarith only [Real.add_one_le_exp (-u)]) L
  let y := (L:ℝ)*u
  have pos : 0 ≤ y := by unfold y; positivity
  have inv : Real.exp (-y) ≤ 1/(1+y) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.add_one_le_exp y])
  refine le_trans ?_ (sub_le_sub_left (h.trans inv) 1)
  change min y 1 / 2 ≤ 1 - 1/(1+y)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  rcases le_total y 1 with h'|h'
  · rw [min_eq_left h']
    nlinarith only [pos,h']
  · rw [min_eq_right h']
    linarith only [h']

end
end MatrixCompletion.Nonadaptive.FrUpper.Tree
