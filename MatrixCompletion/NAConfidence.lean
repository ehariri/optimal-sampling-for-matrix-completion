import MatrixCompletion.NAAmplify
import MatrixCompletion.NAOneMiss

/-! # Confidence-dependent minimax bounds for score-based iid plans

One common entry law, determined by both leverage vectors, is used for
every draw. The estimator also has access to the ordered list of draws.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r k : ℕ} {δ : ℝ}

/-- Budgets that achieve error at most δ on every fixed target. -/
def iidBudgets (n m r : ℕ) (δ : ℝ) : Set ℝ :=
  {b | ∃ k : ℕ, b = k ∧ ∃ (P : Plan n m) (A : Decoder n m k),
    ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ}

def iidMinimax (n m r : ℕ) (δ : ℝ) : ℝ := sInf (iidBudgets n m r δ)

/-- A flat hard instance for every plan and every randomized decoder.
Combine the constant-error and the one-missed-set obstructions. -/
theorem iid_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (small : (k:ℝ) ≤ dimRate n m r δ / 2^11)
    (P : Plan n m) (A : Decoder n m k) :
    ∃ X : Mat n m, ∃ S : CompactSVD X r, scores S = flat n m r ∧
      (∀ j, S.σ j = 1) ∧ δ < error P A S := by
  have hrn := hrm.trans hmn
  by_cases low : (k:ℝ) ≤ scale n m r / 1024
  · obtain ⟨X,S,h,one,bad⟩ := leverage_lower hr hrn hrm low P A
    exact ⟨X,S,h,one,lt_of_lt_of_le (by linarith only [hd]) bad⟩
  refine iid_one_miss hr hrm hmn hn hp hd ?_ P A
  have eq : dimRate n m r δ = scale n m r + ↑(r*n)*(-Real.log δ) := by
    rw [dimRate, scale, max_eq_left hmn, Nat.cast_mul, Real.log_div (by positivity) hp.ne']
    ring
  rw [eq] at small
  linarith only [low,small,Nat.cast_nonneg (α := ℝ) k]

/-- A single score-based product plan and nuclear-norm decoder work for all
admissible matrices at any requested confidence. -/
theorem iid_upper (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hmn : m ≤ n)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (rate : 2^44 * dimRate n m r δ ≤ (k:ℝ))
    {X : Mat n m} (S : CompactSVD X r) :
    error (productPlan hn hm r) (nuclearDecoder n m k) S ≤ δ :=
  (error_le _ _).trans (sub_le_comm.mp (iid_confidence S hn hm hr hmn hp hd rate))

private theorem rate_half (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hp : 0 < δ) (hd : δ ≤ 1/10) : 1/2 ≤ dimRate n m r δ := by
  have hn := hr.trans_le (hrm.trans hmn)
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have lg : 1/2 ≤ Real.log (((n:ℝ)+m)/δ) := by
    have d : (2:ℝ) ≤ ((n:ℝ)+m)/δ :=
      (le_div_iff₀ hp).mpr (by linarith only [two,hd])
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) d]
  have one : (1:ℝ) ≤ ↑(r*n) := by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr hn)
  exact lg.trans (le_mul_of_one_le_left (by linarith) one)

/-- For more than one position, the optimal iid sample complexity is
of order rn log((n+m)/δ), uniformly over all ranks and confidence levels. -/
theorem iid_minimax (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (hp : 0 < δ) (hd : δ ≤ 1/10) :
    dimRate n m r δ / 2^11 ≤ iidMinimax n m r δ ∧
    iidMinimax n m r δ ≤ (2^44 + 2) * dimRate n m r δ := by
  have hn' := hr.trans_le (hrm.trans hmn)
  have hm := hr.trans_le hrm
  have low : ∀ b ∈ iidBudgets n m r δ, dimRate n m r δ / 2^11 ≤ b := by
    rintro _ ⟨k,rfl,P,A,h⟩
    by_contra! small
    obtain ⟨X,S,_,_,bad⟩ := iid_lower hr hrm hmn hn hp hd small.le P A
    exact (not_lt.mpr (h X S)) bad
  let k := ⌈2^44 * dimRate n m r δ⌉₊
  have good : (k:ℝ) ∈ iidBudgets n m r δ := by
    refine ⟨k,rfl,productPlan hn' hm r,nuclearDecoder n m k,fun X S => ?_⟩
    exact iid_upper hn' hm hr hmn hp hd (Nat.le_ceil _) S
  have half := rate_half hr hrm hmn hp hd
  have ub : (k:ℝ) ≤ (2^44 + 2) * dimRate n m r δ := by
    have h : 0 ≤ 2^44 * dimRate n m r δ := mul_nonneg (by positivity) (by linarith)
    exact (Nat.ceil_lt_add_one h).le.trans (by linarith only [half])
  exact ⟨le_csInf ⟨_,good⟩ low, (csInf_le ⟨_,fun _ hb => low _ hb⟩ good).trans ub⟩

/-- With just one position, one draw is necessary and sufficient at every confidence. -/
theorem iid_singleton (hp : 0 < δ) (hd : δ ≤ 1/10) :
    iidMinimax 1 1 1 δ = 1 := by
  have low : ∀ b ∈ iidBudgets 1 1 1 δ, 1 ≤ b := by
    rintro _ ⟨k,rfl,P,A,h⟩
    by_cases hk : k = 0
    · subst k
      have small : ((0:ℕ):ℝ) ≤ scale 1 1 1 / 1024 := by
        simp only [scale, Nat.cast_zero, Nat.cast_one]
        have lg := Real.log_pos (by norm_num : (1:ℝ) < 1+1)
        positivity
      obtain ⟨X,S,_,_,bad⟩ := leverage_lower one_pos le_rfl le_rfl small P A
      linarith only [bad,h X S,hd]
    exact_mod_cast (show 1 ≤ k by omega)
  have good : (1:ℝ) ∈ iidBudgets 1 1 1 δ := by
    let P := productPlan (n:=1) (m:=1) one_pos one_pos 1
    refine ⟨1,by norm_num,P,nuclearDecoder 1 1 1,fun X S => (error_le _ _).trans ?_⟩
    have full (x : Fin 1 → Entry 1 1) : univ.image x = univ := by
      apply eq_univ_of_forall
      exact fun e => mem_image.mpr ⟨0,mem_univ _,Subsingleton.elim _ e⟩
    simp only [full, if_pos (uniqueRecovery_univ X), iid_total 1 _ (P (scores S)).mass,
      sub_self]
    exact hp.le
  exact le_antisymm (csInf_le ⟨1,low⟩ good) (le_csInf ⟨1,good⟩ low)

end
end MatrixCompletion.Nonadaptive
