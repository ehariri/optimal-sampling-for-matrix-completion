import MatrixCompletion.NACross

/-! # Uniform rows and columns without an oracle

A single distribution over masks works for every matrix in the incoherence
class. In particular, the sampling law is independent of both leverage vectors.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Leverage

private theorem uniform_cross_budget {n m r : ℕ} {μ δ : ℝ} (hr : 0 < r)
    (hmn : m ≤ n) (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    (min (n*m) (⌈μ * r * Real.log (2*r/δ)⌉₊ * (n+m)) : ℕ) ≤
      32 * min (↑(n*m) : ℝ) (μ * ↑(r*n) * Real.log ((r:ℝ)/δ)) := by
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have R : 1 ≤ μ*r := one_le_mul_of_one_le_of_one_le hμ rr
  have big : 2 ≤ (r:ℝ)/δ := (le_div_iff₀ hd).mpr (by linarith)
  let l := Real.log ((r:ℝ)/δ)
  have log2 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) big
  have lp : 1/2 ≤ l := by linarith only [log2,Real.log_two_gt_d9]
  have eq : Real.log (2*r/δ) = Real.log 2 + l := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have count : (⌈μ*r * Real.log (2*r/δ)⌉₊ : ℝ) ≤ 4 * (μ*r*l) := by
    have lg : 0 ≤ Real.log (2*r/δ) := by rw [eq]; linarith [Real.log_two_gt_d9]
    have h := Nat.ceil_lt_add_one (show 0 ≤ μ*r*Real.log (2*r/δ) by positivity)
    rw [eq] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left log2 (by positivity : 0 ≤ μ*r),
      mul_le_mul R lp (by norm_num) (by positivity)]
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 32)]
  refine min_le_min ?_ ?_
  · linarith [show (0:ℝ) ≤ n*m by positivity]
  · have a : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have b : 0 ≤ μ*r*l := mul_nonneg (by positivity) (by linarith)
    have c := mul_le_mul count (show (n:ℝ)+m ≤ 2*n by linarith)
      (by positivity) (by positivity)
    change _ ≤ 32 * (μ * (↑r * ↑n) * l)
    linarith only [c,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b]

/-- Uniform crosses attain the rank logarithm without access to leverage scores. -/
theorem uniform_joint_upper {n m r : ℕ} {μ δ : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ w : Weight n m, IsLaw w ∧
      (∀ Ω, w Ω ≠ 0 → (Ω.card:ℝ) ≤ 32 * min (↑(n*m) : ℝ)
        (μ * ↑(r*n) * Real.log ((r:ℝ)/δ))) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S μ →
        1-δ ≤ chance w (fun Ω => SameRankUnique r Ω X) := by
  let p := fun _ : Fin n => 1/(n:ℝ)
  let q := fun _ : Fin m => 1/(m:ℝ)
  let t := ⌈μ*r * Real.log (2*r/δ)⌉₊
  have np : 0 < n := hr.trans_le (hrm.trans hmn)
  have mp : 0 < m := hr.trans_le hrm
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have R : 1 ≤ μ*r := one_le_mul_of_one_le_of_one_le hμ rr
  have hp (i) : 0 ≤ p i := by unfold p; positivity
  have hq (i) : 0 ≤ q i := by unfold q; positivity
  have sp : ∑ i, p i = 1 := by simp [p,np.ne']
  have sq : ∑ i, q i = 1 := by simp [q,mp.ne']
  refine ⟨crossLaw p q t,cross_law hp sp hq sq t,?_,?_⟩
  · intro Ω hΩ
    exact (Nat.cast_le.mpr (cross_size hΩ)).trans (uniform_cross_budget hr hmn hμ hd hu)
  · intro X S inc
    apply cross_success S hp sp hq sq R _ _ hr hd (by linarith) (Nat.le_ceil _)
    · intro i
      simpa only [p,← mul_div_assoc,mul_one,lev] using inc.1 i
    · intro i
      simpa only [q,← mul_div_assoc,mul_one,lev] using inc.2 i

end
end MatrixCompletion.Nonadaptive
