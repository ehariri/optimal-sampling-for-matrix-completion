import MatrixCompletion.NAModel
import MatrixCompletion.LevMinimax

/-! # Confidence amplification by pooling independent records

The product distribution is kept fixed across all draws. Failure of an
increasing event on a pooled record implies failure on each of its batches.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r k : ℕ} {δ : ℝ}

private def fail (p : Law n m) (E : Sample n m → Prop) (k : ℕ) : ℝ :=
  ∑ x : Fin k → Entry n m, if E (univ.image x) then 0 else ∏ t, p.prob (x t)

private theorem fail_eq (p : Law n m) (E : Sample n m → Prop) (k : ℕ) :
    fail p E k = 1 - ∑ x : Fin k → Entry n m,
      if E (univ.image x) then ∏ t, p.prob (x t) else 0 := by
  rw [← iid_total k p.prob p.mass, ← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp

private theorem fail_add (p : Law n m) (E : Sample n m → Prop)
    (inc : Monotone E) (a b : ℕ) :
    fail p E (a+b) ≤ fail p E a * fail p E b := by
  unfold fail
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Entry n m) a b), Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  change (if E (univ.image (Fin.append x y)) then 0 else
    ∏ t, p.prob ((Fin.append x y) t)) ≤ _
  by_cases h : E (univ.image (Fin.append x y))
  · rw [if_pos h]
    apply mul_nonneg <;> split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => p.nonneg _
  have hx : ¬ E (univ.image x) := by
    intro hx
    apply h
    refine inc ?_ hx
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨Fin.castAdd b i,mem_univ _,by simp⟩
  have hy : ¬ E (univ.image y) := by
    intro hy
    apply h
    refine inc ?_ hy
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨Fin.natAdd a i,mem_univ _,by simp⟩
  rw [if_neg h,if_neg hx,if_neg hy,Fin.prod_univ_add]
  simp

private theorem pooled (p : Law n m) (E : Sample n m → Prop)
    (inc : Monotone E) (b T : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (bound : fail p E b ≤ a) (count : T*b ≤ k) :
    fail p E k ≤ a^T := by
  induction T generalizing k with
  | zero =>
    rw [pow_zero,fail_eq]
    exact sub_le_self _ (sum_nonneg fun _ _ => by
      split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => p.nonneg _)
  | succ t ih =>
    rw [Nat.succ_mul] at count
    rw [show k = b + (k-b) by omega,pow_succ']
    have nonneg : 0 ≤ fail p E (k-b) := sum_nonneg fun _ _ => by
      split <;> first | exact le_rfl | exact prod_nonneg fun _ _ => p.nonneg _
    exact (fail_add p E inc b (k-b)).trans
      (mul_le_mul bound (ih (k := k-b) (by omega)) nonneg ha)

private theorem batch_counts {D R : ℝ} (hD : 2 ≤ D) (hR : 1 ≤ R)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (rate : 2^44 * (R * Real.log (D/δ)) ≤ (k:ℝ)) :
    ∃ b T : ℕ, 2^43 * (R * Real.log D) ≤ (b:ℝ) ∧
      T*b ≤ k ∧ (D⁻¹^3)^T ≤ δ := by
  have pd : 0 < D := by linarith
  have pr : 0 < R := by linarith
  have hl : 1/2 ≤ Real.log D := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hD, Real.log_two_gt_d9]
  have pl : 0 < Real.log D := by linarith
  have nd : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith))
  let b := ⌈2^43 * (R * Real.log D)⌉₊
  let T := ⌈-Real.log δ / Real.log D⌉₊
  refine ⟨b,T,Nat.le_ceil _,?_,?_⟩
  · have lo : (1:ℝ)/2 ≤ R * Real.log D :=
      hl.trans (le_mul_of_one_le_left pl.le hR)
    have bh : (b:ℝ) ≤ 2^44 * (R * Real.log D) :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^43 * (R * Real.log D))).le.trans
        (by linarith only [lo])
    have th : (T:ℝ) ≤ -Real.log δ / Real.log D + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg nd pl.le)).le
    have bp := mul_le_mul th bh (Nat.cast_nonneg b) (by positivity)
    rw [Real.log_div pd.ne' hp.ne'] at rate
    have eq : (-Real.log δ / Real.log D + 1) * (2^44 * (R * Real.log D)) =
        2^44 * (R * (Real.log D - Real.log δ)) := by field_simp; ring
    rw [eq] at bp
    exact_mod_cast bp.trans rate
  · have th : -Real.log δ ≤ (T:ℝ) * Real.log D := (div_le_iff₀ pl).mp (Nat.le_ceil _)
    rw [← Real.log_le_log_iff (by positivity) hp, Real.log_pow, Real.log_pow, Real.log_inv]
    norm_num
    linarith only [th,nd]

/-- Pool iid batches of product-plan draws without changing the sampling law.
The same nuclear-norm program works for every requested confidence. -/
theorem iid_confidence {X : Mat n m} (S : CompactSVD X r)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hmn : m ≤ n)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (rate : 2^44 * dimRate n m r δ ≤ (k:ℝ)) :
    1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (productPlan hn hm r (scores S)).prob (x t) else 0 := by
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have one : (1:ℝ) ≤ ↑(r*n) := by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr hn)
  obtain ⟨b,T,base,count,tail⟩ := batch_counts two one hp hd rate
  have bnd : 8796093022208 * (r:ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m) ≤ b := by
    simpa only [max_eq_left hmn, Nat.cast_mul, mul_assoc,
      show (2:ℝ)^43 = 8796093022208 by norm_num] using base
  let p := productPlan hn hm r (scores S)
  let E (Ω : Sample n m) := UniqueRecovery Ω X
  have prob : fail p E b ≤ ((n:ℝ)+m)⁻¹^3 := by
    rw [fail_eq,sub_le_comm]
    exact product_recovery S hn hm hr bnd
  have h := (pooled p E (Sampling.uniqueRecovery_monotone X) b T _ (by positivity)
    prob count).trans tail
  rw [fail_eq,sub_le_comm] at h
  exact h

end
end MatrixCompletion.Nonadaptive
