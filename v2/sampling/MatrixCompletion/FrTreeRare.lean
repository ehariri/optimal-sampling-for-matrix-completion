import MatrixCompletion.FrTreeBase
import MatrixCompletion.FrTreeBounds
import MatrixCompletion.BorListKernel

/-!
# Rare-success iid sampling from the ordered-list hypothesis

Above the threshold R require one dimension drop per draw. At or below R
give each dimension L opportunities. A uniform guess from the resulting
Borel list then supplies the last factor in the success probability.
-/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Finset Classical Real Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton

namespace Tree
variable {ι : Type} [Fintype ι] {p : ι → ℝ}
    {D : ∀ k : ℕ, (Fin k → ι) → ℕ} {C : ℝ} {R h : ℕ}

private theorem combine (hr : 0 < R) (le : h ≤ R) {z : ℝ} (hz : 0 ≤ z) :
    exp (-6*(R:ℝ))*z^R ≤ fac R R * (z/2)^R * ((fac R h)^2 * (1/8)^h) := by
  have core : exp (-3*(R:ℝ)) ≤ (1/16)^R := by
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (16:ℝ) ≤ (2.7:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  calc
    _ = (exp (-(R:ℝ))*exp (-(R:ℝ))^2) * exp (-3*(R:ℝ)) * z^R := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]
      congr 2
      ring
    _ ≤ (fac R R * (fac R h)^2) * (1/16)^R * z^R := by
      have nn := fac_nn R R
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (fac_lower hr le_rfl) (pow_le_pow_left₀ (exp_pos _).le (fac_lower hr le) _)
          (by positivity) nn) core (by positivity) (by positivity)) (by positivity)
    _ = fac R R * (z/2)^R * ((fac R h)^2 * (1/8)^R) := by
      rw [show (1:ℝ)/16 = (1/2)*(1/8) by norm_num, mul_pow, div_pow]
      simp only [div_pow,one_pow]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) le) (sq_nonneg _))
        (mul_nonneg (fac_nn R R) (by positivity))

/-- The two descent estimates suffice for an arbitrary history process. -/
theorem probability (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (init : ∀ x, D 0 x ≤ R+h)
    (mono : ∀ k x i, D (k+1) (Fin.cons i x) ≤ D k x)
    (hr : 0 < R) (cap : (R:ℝ) ≤ C) (le : h ≤ R)
    (slow : ∀ k x, (D k x:ℝ)/C ≤ ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0)
    (fast : ∀ k x, ((D k x - R : ℕ):ℝ)^2 / (8*(R:ℝ)^2) ≤
      ∑ i, if D (k+1) (Fin.cons i x) < D k x then p i else 0) (L : ℕ) :
    exp (-6*(R:ℝ))*min ((L:ℝ)*R/C) 1 ^ R ≤ reached p D (h+L*R) 0 := by
  have cn : 0 < C := lt_of_lt_of_le (by positivity) cap
  have above := high hp mass mono hr fast 0 h le
  rw [Nat.zero_add,reached_zero p init,mul_one] at above
  refine (combine hr le (by positivity : 0 ≤ min ((L:ℝ)*R/C) 1)).trans ?_
  exact (mul_le_mul_of_nonneg_left above (mul_nonneg (fac_nn R R) (by positivity))).trans
    (low hp mass mono hr cap slow h R L le_rfl)

end Tree

variable {n m r : ℕ} {α : ℝ}

/-- The list and the uniform-guess kernel see the ordered observations.
Only the proof uses the dimension process associated with a given target. -/
theorem rare_of_lists (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (lists : OrderedLists n m r α) : Rare n m r α := by
  intro L _ u v su sv real
  obtain ⟨law,_,N,hN,hsize,F,meas,ok⟩ := lists u v su sv real
  let R := r*n
  let h := r*(n+m-r) - R
  let k := h+L*R
  let C := 4*B n m r α
  have rp : 0 < R := Nat.mul_pos (by omega) (by omega)
  have le : h ≤ R := by
    have t : r*(n+m-r) ≤ r*(n+n) := Nat.mul_le_mul_left r (by omega)
    rw [Nat.mul_add] at t
    unfold h R
    omega
  have cap : (R:ℝ) ≤ C := by
    have bp := B_ge (n:=n) hrm ha
    rw [show R = r*n from rfl,Nat.cast_mul]
    unfold C
    linarith only [bp, R_ge hr hrm hmn]
  have cp : 0 < C := lt_of_lt_of_le (by positivity) cap
  choose A guess using fun x => bor_list_rule hN (F k x) (meas k x)
  refine ⟨law,A,fun X S hu hv => ?_⟩
  obtain ⟨d,init,mono,slow,fast,hit⟩ := ok X S hu hv
  have start (x) : d 0 x ≤ R+h := (init x).trans (by unfold h; omega)
  have fast' : ∀ j x, ((d j x - R : ℕ):ℝ)^2 / (8*(R:ℝ)^2) ≤
      ∑ i, if d (j+1) (Fin.cons i x) < d j x then law.prob i else 0 := by
    simpa only [R,Nat.cast_mul] using fast
  have reach := Tree.probability law.nonneg law.mass start mono rp cap le slow fast' L
  have rn : (R:ℝ) = r*(n:ℝ) := Nat.cast_mul r n
  have cover : exp (-3*(R:ℝ)) ≤ 1/(N:ℝ) := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rwa [rn])
  let z := min ((L:ℝ)*R/C) 1
  have pos : 0 ≤ z := by unfold z; positivity
  calc
    _ = (exp (-6*(R:ℝ))*z^R) * exp (-3*(R:ℝ)) := by
      unfold z C
      rw [rn, mul_right_comm, ← exp_add]
      congr 2
      ring
    _ ≤ Tree.reached law.prob d k 0 * (1/(N:ℝ)) :=
      mul_le_mul reach cover (exp_pos _).le (Tree.reached_nonneg law.nonneg d k 0)
    _ ≤ _ := by
      rw [Tree.reached,sum_mul]
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i hx
        exact mul_le_mul_of_nonneg_left
          (guess x _ X (hit k x (Nat.eq_zero_of_le_zero hx)))
          (prod_nonneg fun _ _ => law.nonneg _)
      · rw [zero_mul]
        exact mul_nonneg (prod_nonneg fun _ _ => law.nonneg _) (BorRule.nonneg _ _ _)

end
end MatrixCompletion.Nonadaptive.FrUpper
