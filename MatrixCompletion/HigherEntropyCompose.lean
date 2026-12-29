import MatrixCompletion.HigherEntropyFirst
import MatrixCompletion.BorShort

/-! # Composition of two independent batches with measurable decision rules -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton

namespace Entropy
variable {n m r D k ℓ N : ℕ} {R a b : ℝ} {z : Scores n m} {π : Law n m}

theorem batch_exponent (hr : 0 < r) (ha : 16*(r:ℝ) ≤ a) (hu : a ≤ R)
    (hk : 2*R * (8 + Real.log (R/a)) ≤ k) :
    Real.exp (-a/2) ≤
      Real.exp (-a/8) * Real.exp (-(2*r) - 14*R*Real.exp (-(k:ℝ)/(2*R))) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ha
  have rp := ap.trans_le hu
  have exp8 : 256 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = (8:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (256:ℝ) ≤ 2^8)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have e : Real.exp (-(k:ℝ)/(2*R)) ≤ (1/256)*(a/R) := by
    have h : -(k:ℝ)/(2*R) ≤ -(8 + Real.log (R/a)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hk])
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log (by positivity),
      inv_div,← one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) exp8)
      (by positivity)
  have x := mul_le_mul_of_nonneg_left e (show 0 ≤ 14*R by positivity)
  rw [show 14*R*(1/256*(a/R)) = 14*a/256 by field_simp] at x
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [ha,ap,x]

/-- A decision rule for each pair of masks can restrict the data to their
union. Breaking the ordered record into two blocks preserves the product law. -/
theorem assemble
    (F : Sample n m → Fin N → Mat n m → Mat n m)
    (A : Sample n m → Sample n m → BorRule n m)
    (first : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
            if ∃ i, F (univ.image x) i (sampleProj (univ.image x) X) = X
            then ∏ t, π.prob (x t) else 0)
    (second : ∀ Ω : Sample n m, ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          (∃ i, F Ω i (sampleProj Ω X) = X) →
          b ≤ ∑ y : Fin ℓ → Entry n m, (∏ j, π.prob (y j)) *
            (A Ω (univ.image y)).success (Ω ∪ univ.image y) X)
    (bp : 0 ≤ b) :
    ∃ C : (Fin (k+ℓ) → Entry n m) → BorRule n m,
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
        Real.exp (-a/8) * b ≤ ∑ t, (∏ j, π.prob (t j)) *
          (C t).success (univ.image t) X := by
  let eq := Fin.appendEquiv (α := Entry n m) k ℓ
  let C (x : Fin k → Entry n m) (y : Fin ℓ → Entry n m) :=
    (A (univ.image x) (univ.image y)).restrict (univ.image x ∪ univ.image y)
  refine ⟨fun t => C (eq.symm t).1 (eq.symm t).2, fun X S hs => ?_⟩
  rw [← eq.sum_comp,Fintype.sum_prod_type]
  refine (mul_le_mul_of_nonneg_right (first X S hs) bp).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i, F (univ.image x) i (sampleProj (univ.image x) X) = X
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

/-- Common specification for a measurable second batch on finite candidate lists. -/
def BorelLists (n m r : ℕ) : Prop :=
  ∀ {N : ℕ} {L B : ℝ} {p : Law n m} {z : Scores n m},
    0 < N → (N:ℝ) ≤ Real.exp L → 0 ≤ L → 0 < r → 1 ≤ B →
    (∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) →
    ∀ k : ℕ, ∀ Ω : Sample n m,
      ∀ F : Fin N → Mat n m → Mat n m, (∀ i, Measurable (F i)) →
        ∃ A : Sample n m → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          (∃ i, F i (sampleProj Ω X) = X) →
          Real.exp (-(2*r) - L * Real.exp (-(k:ℝ)/B)) ≤
            ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) *
              (A (univ.image x)).success (Ω ∪ univ.image x) X

theorem borel_iid_via (second : BorelLists n m r)
    (h : BorTangentLists n m r D 14) (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hD : (D:ℝ) ≤ 2*(r*(n:ℝ))) (ha : 16*(r:ℝ) ≤ a) (hu : a ≤ r*(n:ℝ))
    (hk : 2*(r*(n:ℝ)) * (8 + Real.log ((r*(n:ℝ))/a)) ≤ k) :
    ∀ z, Realized r z → ∃ π : Law n m, ∃ A : (Fin (k+k) → Entry n m) → BorRule n m,
      ∀ X (S : CompactSVD X r), scores S = z →
        Real.exp (-a/2) ≤ ∑ x, (∏ j, π.prob (x j)) * (A x).success (univ.image x) X := by
  intro z hz
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨π,N,hN,size,dom,F,meas,first⟩ := tangent_batch h hr hrm hmn hz hD ap hu hk
  have hB : 1 ≤ 2*(r*(n:ℝ)) := by
    have hn : 1 ≤ r*n := Nat.mul_pos hr (hr.trans_le (hrm.trans hmn))
    have rn : (1:ℝ) ≤ r*(n:ℝ) := by exact_mod_cast hn
    linarith
  choose A next using fun Ω => second hN size (by positivity) hr hB dom k Ω (F Ω) (meas Ω)
  obtain ⟨C,ok⟩ := assemble F A first next (Real.exp_pos _).le
  exact ⟨π,C,fun X S hs => (batch_exponent hr ha hu hk).trans (ok X S hs)⟩

end Entropy
end
end MatrixCompletion.Nonadaptive
