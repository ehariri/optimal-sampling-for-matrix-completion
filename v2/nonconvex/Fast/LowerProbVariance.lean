import Fast.LowerProbLaw
import Fast.LowerProbSigns

/-!
# How many signs remain hidden?

The expansion of the second moment is adapted from MatrixCompletion.LevMiss
in the local optimal-sampling-for-matrix-completion-four project. Here
we estimate the full ambiguity factor, obtaining a vanishing bound on
success for a fixed input even when the decoder is randomized.
-/

open Finset MatrixCompletion MatrixCompletion.Minimax
open scoped Classical
noncomputable section
namespace Fast.LowerBound

/-- A pointwise Chebyshev bound on the survival probability. If at least
half the expected number of signs are hidden, use 2^u ≥ u. -/
theorem survival_majorant {a : ℝ} (ha : 0 < a) (u : ℕ) :
    (1 / (2:ℝ)^u) * a^2 ≤ 4*((u:ℝ)-a)^2 + 2*a := by
  rcases le_or_gt a (2*(u:ℝ)) with h|h
  · have hu : (u:ℝ) ≤ 2^u := by exact_mod_cast Nat.lt_two_pow_self.le
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact (show a^2 = a*a by ring).le.trans
      ((mul_le_mul_of_nonneg_left (by linarith only [h,hu] : a ≤ 2*2^u) ha.le).trans_eq (by ring))
  · have hu : 1/(2:ℝ)^u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    apply (mul_le_of_le_one_left (sq_nonneg a) hu).trans
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr h.le)
      (by linarith only [h,ha] : 0 ≤ 3*a - 2*(u:ℝ))]

namespace Law
variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

def mean (P : Law I) (B : Fin k → Finset I) := ∑ i, P.miss (B i)

private def indicator (B : Fin k → Finset I) (Ω : Finset I) (i : Fin k) : ℝ :=
  if Disjoint Ω (B i) then 1 else 0

omit [Fintype I] in
private theorem count_eq (B : Fin k → Finset I) (Ω : Finset I) :
    (unseen B Ω:ℝ) = ∑ i, indicator B Ω i := by
  rw [unseen,← sum_boole]
  rfl

theorem first (P : Law I) (B : Fin k → Finset I) :
    P.avg (fun Ω => (unseen B Ω:ℝ)) = P.mean B := by
  simp only [avg,count_eq,mul_sum]
  rw [sum_comm]
  simp [mean,miss,indicator,mul_ite]

theorem second {P : Law I} (hP : P.Negative) {B : Fin k → Finset I}
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    P.avg (fun Ω => (unseen B Ω:ℝ)^2) ≤ P.mean B ^ 2 + P.mean B := by
  have pair (i j : Fin k) :
      ∑ Ω, P.w Ω * (indicator B Ω i * indicator B Ω j) ≤
        P.miss (B i) * P.miss (B j) + if i = j then P.miss (B i) else 0 := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      apply le_trans _ (le_add_of_nonneg_left (mul_self_nonneg _))
      apply le_of_eq
      refine sum_congr rfl fun Ω _ => ?_
      unfold indicator
      split <;> simp
    rw [if_neg he,add_zero]
    apply le_trans _ (hP _ _ (hd i j he))
    apply le_of_eq
    refine sum_congr rfl fun Ω _ => ?_
    by_cases hi : Disjoint Ω (B i) <;> by_cases hj : Disjoint Ω (B j) <;>
      simp [indicator,hi,hj,disjoint_union_right]
  calc
    _ = ∑ i, ∑ j, ∑ Ω, P.w Ω * (indicator B Ω i * indicator B Ω j) := by
      unfold avg
      simp_rw [count_eq,sq,sum_mul_sum,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i, ∑ j, (P.miss (B i) * P.miss (B j) + if i = j then P.miss (B i) else 0) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
    _ = _ := by simp [mean,sq,sum_mul_sum,sum_add_distrib]

theorem variance {P : Law I} (hP : P.Negative) {B : Fin k → Finset I}
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    P.avg (fun Ω => ((unseen B Ω:ℝ) - P.mean B)^2) ≤ P.mean B := by
  let a := P.mean B
  have e (Ω : Finset I) :
      P.w Ω * ((unseen B Ω:ℝ)-a)^2 =
        P.w Ω * (unseen B Ω:ℝ)^2 - (P.w Ω * (unseen B Ω:ℝ)) * (2*a) + P.w Ω * a^2 := by ring
  have h₁ := P.first B
  have h₂ := second hP hd
  unfold avg at h₁ h₂
  change ∑ Ω, P.w Ω * ((unseen B Ω:ℝ)-a)^2 ≤ _
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,h₁,P.total]
  unfold a
  linarith only [h₂]

theorem survival {P : Law I} (hP : P.Negative) {B : Fin k → Finset I}
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (ha : 0 < P.mean B) :
    P.avg (fun Ω => 1 / (2:ℝ)^(unseen B Ω)) ≤ 6 / P.mean B := by
  let a := P.mean B
  apply le_of_mul_le_mul_right _ (pow_pos ha 2)
  calc
    _ = ∑ Ω, P.w Ω * ((1 / (2:ℝ)^(unseen B Ω)) * a^2) := by
      simp only [avg,sum_mul,mul_assoc,a]
    _ ≤ ∑ Ω, P.w Ω * (4*((unseen B Ω:ℝ)-a)^2 + 2*a) :=
      sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (survival_majorant ha _) (P.nonneg Ω)
    _ = 4 * P.avg (fun Ω => ((unseen B Ω:ℝ) - a)^2) + 2*a := by
      simp only [mul_add, mul_left_comm (P.w _) 4, sum_add_distrib, ← mul_sum, ← sum_mul,
        P.total,one_mul,avg]
    _ ≤ 4*a + 2*a := by gcongr; exact variance hP hd
    _ = _ := by unfold a; field_simp; ring

end Law

/-- Average first over the input signs, then fix one matrix. That
matrix does not depend on the observed mask or on the decoder's coins. -/
theorem fixed_adversary {n m : ℕ} (F : PairedInputs n m)
    (P : Law (Entry n m)) (A : Decoder n m) :
    ∃ b : F.states, P.avg (success A (F.matrix b)) ≤
      P.avg (fun Ω => 1/(2:ℝ)^(unseen F.cells Ω)) := by
  letI := F.count
  letI := F.inhabited
  have hav :
      ∑ b, P.avg (success A (F.matrix b)) ≤
        ∑ _ : F.states, P.avg (fun Ω => 1/(2:ℝ)^(unseen F.cells Ω)) := by
    unfold Law.avg
    rw [sum_comm,sum_comm (s := (univ : Finset F.states))]
    apply sum_le_sum
    intro Ω _
    rw [← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (paired_success F Ω A) (P.nonneg Ω)
  obtain ⟨b,_,h⟩ := exists_le_of_sum_le univ_nonempty hav
  exact ⟨b,h⟩

end Fast.LowerBound
