import MatrixCompletion.HigherFixedPotential
import MatrixCompletion.NACross

/-! # Spanning a frame at every success level -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Module Leverage
variable {n m r t : ℕ} {R a : ℝ}

/-- After this many draws the product lower bound reaches exp(-a/2). -/
theorem draw_cover_size (hr : 0 < r) (hR : (r:ℝ) ≤ R) (ha : 0 < a)
    (ht : R * (3 + max 0 (Real.log ((r:ℝ)/a))) ≤ (t:ℝ)) :
    Real.exp (-a/2) ≤ (max 0 (1 - Real.exp (-((t:ℝ)-r)/R)))^r := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have Rp := rp.trans_le hR
  let u := max 0 (Real.log ((r:ℝ)/a))
  have uz : 0 ≤ u := le_max_left _ _
  have ul : Real.log ((r:ℝ)/a) ≤ u := le_max_right _ _
  let x := Real.exp (-((t:ℝ)-r)/R)
  have xp : 0 < x := Real.exp_pos _
  have h : x ≤ Real.exp (-(1+1)) * Real.exp (-u) := by
    rw [← Real.exp_add,Real.exp_le_exp,div_le_iff₀ Rp]
    change R * (3 + u) ≤ _ at ht
    linarith only [ht,hR]
  have fourth : Real.exp (-(1+1)) ≤ 1 / 4 := by
    rw [Real.exp_neg, Real.exp_add,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [Real.add_one_le_exp 1]
  have xq : x ≤ 1/4 :=
    (h.trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr uz)))).trans fourth
  have xa : x ≤ 1/4 * (a / r) := by
    refine h.trans (mul_le_mul fourth ?_ (Real.exp_pos _).le (by norm_num))
    have e := Real.exp_le_exp.mpr (neg_le_neg ul)
    rw [Real.exp_neg (Real.log _),Real.exp_log (by positivity),inv_div] at e
    exact e
  have pos : 0 < 1-x := by linarith only [xq]
  have inv : (1-x)⁻¹ ≤ 1+2*x := (inv_le_iff_one_le_mul₀ pos).mpr
    (by nlinarith only [mul_nonneg xp.le (show 0 ≤ 1-2*x by linarith only [xq])])
  have lg : -(2*x) ≤ Real.log (1-x) := by
    linarith only [inv,Real.one_sub_inv_le_log_of_pos pos]
  change _ ≤ (max 0 (1-x))^r
  rw [max_eq_right pos.le,← Real.exp_log (pow_pos pos r), Real.log_pow,Real.exp_le_exp]
  rw [← mul_div_assoc,le_div_iff₀ rp] at xa
  linarith only [xa,mul_le_mul_of_nonneg_left lg rp.le]

private def missingDim (U : Mat n r) (k : ℕ) (x : Fin k → Fin n) : ℕ :=
  r - finrank ℝ (rowSpan U x)

private theorem span_dim_le (U : Mat n r) (k : ℕ) (x : Fin k → Fin n) :
    finrank ℝ (rowSpan U x) ≤ r := by
  simpa only [finrank_pi,Fintype.card_fin] using (rowSpan U x).finrank_le

private theorem span_step (U : Mat n r) (k : ℕ) (x : Fin k → Fin n) (i : Fin n) :
    rowSpan U x ≤ rowSpan U (Fin.cons i x) := by
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,by simp⟩

private theorem missing_drop (U : Mat n r) (gram : U.transpose * U = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hR : 0 < R)
    (dom : ∀ i, lev U i ≤ R * p i) (k : ℕ) (x : Fin k → Fin n) :
    (missingDim U k x:ℝ) / R ≤
      ∑ i, if missingDim U (k+1) (Fin.cons i x) < missingDim U k x then p i else 0 := by
  conv_lhs => rw [missingDim, Nat.cast_sub (span_dim_le U k x)]
  rw [div_le_iff₀' hR]
  refine (sub_le_sub_left (leverage_in_span U gram (rowSpan U x)) _).trans ?_
  conv_lhs => lhs; rw [← sum_lev U gram]
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : U i ∈ rowSpan U x
  · rw [if_pos h,sub_self]
    split <;> exact mul_nonneg hR.le (by first | exact hp i | exact le_rfl)
  have mem : U i ∈ rowSpan U (Fin.cons i x) :=
    Submodule.subset_span ⟨0,by simp⟩
  have lt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (span_step U k x i) (fun h' => h (h' mem)))
  have dec : missingDim U (k+1) (Fin.cons i x) < missingDim U k x := by
    have top := span_dim_le U (k+1) (Fin.cons i x)
    unfold missingDim
    omega
  rw [if_neg h,sub_zero,if_pos dec]
  exact dom i

/-- The two imperfect-score and exact-score versions differ in the
factor R dominating the leverage of each sampled row. -/
theorem higher_span (U : Mat n r) (gram : U.transpose * U = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hr : 0 < r) (hR : (r:ℝ) ≤ R) (dom : ∀ i, lev U i ≤ R * p i)
    (ha : 0 < a) (ht : R * (3 + max 0 (Real.log ((r:ℝ)/a))) ≤ (t:ℝ)) :
    Real.exp (-a/2) ≤ ∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then ∏ j, p (x j) else 0 := by
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have eq (x : Fin t → Fin n) : missingDim U t x = 0 ↔ rowSpan U x = ⊤ := by
    constructor
    · intro h
      by_contra bad
      have gap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
      rw [finrank_top,finrank_pi,Fintype.card_fin] at gap
      unfold missingDim at h
      omega
    · intro h
      rw [missingDim,h,finrank_top,finrank_pi,Fintype.card_fin,Nat.sub_self]
  have mono (k x i) : missingDim U (k+1) (Fin.cons i x) ≤ missingDim U k x :=
    Nat.sub_le_sub_left (Submodule.finrank_mono (span_step U k x i)) r
  have g := draw_cover Rp hp sp (missingDim U) r (fun _ => Nat.sub_le _ _) mono
    (missing_drop U gram hp Rp dom) t
  simpa only [eq] using (draw_cover_size hr hR ha ht).trans g

end
end MatrixCompletion.Nonadaptive
