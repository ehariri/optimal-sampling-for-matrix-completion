import MatrixCompletion.FrEntropyBorel
import MatrixCompletion.FrTreeBase
import MatrixCompletion.BorShort

/-! # Composition of two independent batches with measurable decision rules -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton

namespace FrEntropy
variable {n m r D k ℓ N : ℕ} {R a b : ℝ} {z : Scores n m} {π : Law n m}

theorem batch_exponent {B : ℝ} (ap : 0 < a) (ha : 8 * overhead n r ≤ a)
    (hu : a ≤ R) (bp : 0 < B) (hk : B * (8 + Real.log (R/a)) ≤ k) :
    Real.exp (-a/2) ≤
      Real.exp (-a/8) * Real.exp (-(overhead n r) - 3*R*Real.exp (-(k:ℝ)/B)) := by
  have rp := ap.trans_le hu
  have exp8 : 256 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = (8:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (256:ℝ) ≤ 2^8)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have e : Real.exp (-(k:ℝ)/B) ≤ (1/256)*(a/R) := by
    have h : -(k:ℝ)/B ≤ -(8 + Real.log (R/a)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hk])
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log (by positivity),
      inv_div,← one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) exp8)
      (by positivity)
  have x := mul_le_mul_of_nonneg_left e (show 0 ≤ 3*R by positivity)
  rw [show 3*R*(1/256*(a/R)) = 3*a/256 by field_simp] at x
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [ha,ap,x]

/-- A decision rule for each pair of masks can restrict the data to their
union. Breaking the ordered record into two blocks preserves the product law. -/
theorem assemble
    (F : (Fin k → Entry n m) → Fin N → Mat n m → Mat n m)
    (A : (Fin k → Entry n m) → Sample n m → BorRule n m)
    (first : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S ≤ z →
          Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
            if ∃ i, F x i (sampleProj (univ.image x) X) = X
            then ∏ t, π.prob (x t) else 0)
    (second : ∀ x : Fin k → Entry n m, ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S ≤ z →
          (∃ i, F x i (sampleProj (univ.image x) X) = X) →
          b ≤ ∑ y : Fin ℓ → Entry n m, (∏ j, π.prob (y j)) *
            (A x (univ.image y)).success (univ.image x ∪ univ.image y) X)
    (bp : 0 ≤ b) :
    ∃ C : (Fin (k+ℓ) → Entry n m) → BorRule n m,
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S ≤ z →
        Real.exp (-a/8) * b ≤ ∑ t, (∏ j, π.prob (t j)) *
          (C t).success (univ.image t) X := by
  let eq := Fin.appendEquiv (α := Entry n m) k ℓ
  let C (x : Fin k → Entry n m) (y : Fin ℓ → Entry n m) :=
    (A x (univ.image y)).restrict (univ.image x ∪ univ.image y)
  refine ⟨fun t => C (eq.symm t).1 (eq.symm t).2, fun X S hs => ?_⟩
  rw [← eq.sum_comp,Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_right (first X S hs) bp).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i, F x i (sampleProj (univ.image x) X) = X
  · rw [if_pos h]
    refine (mul_le_mul_of_nonneg_left (second _ X S hs h)
      (prod_nonneg fun _ _ => π.nonneg _)).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have incl : univ.image x ∪ univ.image y ⊆ univ.image (eq (x,y)) := by
      intro e he
      rcases mem_union.mp he with hx|hy
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨Fin.castAdd ℓ i,mem_univ _,by simp [eq,Fin.appendEquiv]⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨Fin.natAdd k i,mem_univ _,by simp [eq,Fin.appendEquiv]⟩
    simp only [Equiv.symm_apply_apply,C,BorRule.restrict_success _ incl]
    rw [Fin.prod_univ_add]
    simp [eq,Fin.appendEquiv,mul_assoc]
  rw [if_neg h,zero_mul]
  exact sum_nonneg fun _ _ => mul_nonneg
    (prod_nonneg fun _ _ => π.nonneg _) (BorRule.nonneg _ _ _)


theorem first_success {B : ℝ} {d : ∀ k : ℕ, (Fin k → Entry n m) → ℕ} (init : ∀ x, d 0 x ≤ r*(n+m-r))
    (mono : ∀ k x i, d (k+1) (Fin.cons i x) ≤ d k x)
    (drop : ∀ k x, (d k x:ℝ)/B ≤
      ∑ i, if d (k+1) (Fin.cons i x) < d k x then π.prob i else 0)
    (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n)
    (hR : 2*((r:ℝ)*n) ≤ B) (ap : 0 < a) (hu : a ≤ (r:ℝ)*n)
    (hk : B*(8 + Real.log ((r*(n:ℝ))/a)) ≤ k) :
    Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
      if d k x = 0 then ∏ t, π.prob (x t) else 0 := by
  let R := (r:ℝ)*n
  have rp : 0 < R := by unfold R; positivity
  have bp : 0 < B := lt_of_lt_of_le (by positivity) hR
  have hp : 0 < 2*(r*n) := by positivity
  have count : ((2*(r*n):ℕ):ℝ) = 2*R := by unfold R; push_cast; rfl
  have size : B * (3 + max 0 (Real.log (((2*(r*n):ℕ):ℝ)/(a/4)))) ≤ k := by
    rw [count,show 2*R/(a/4) = 8*(R/a) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have l := Real.log_nonneg ((one_le_div ap).mpr hu)
    have e : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (3:ℝ) = (3:ℕ)*1 by norm_num,
        Real.exp_nat_mul]
      exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ bp.le) hk
    rw [← le_sub_iff_add_le']
    exact max_le (by linarith only [l]) (by unfold R; linarith only [e])
  have dim : r*(n+m-r) ≤ 2*(r*n) :=
    (Nat.mul_le_mul_left r (show n+m-r ≤ n+n by omega)).trans_eq (by ring)
  have low := draw_cover_size hp (count.le.trans hR) (by positivity : 0 < a/4) size
  rw [show -(a/4)/2 = -a/8 by ring] at low
  exact low.trans (draw_cover bp π.nonneg π.mass d _ (fun x => (init x).trans dim)
    mono drop k)

end FrEntropy
end
end MatrixCompletion.Nonadaptive

