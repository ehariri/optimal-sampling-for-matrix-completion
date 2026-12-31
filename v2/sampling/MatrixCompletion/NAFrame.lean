import MatrixCompletion.LevSplit

/-! # Rank growth under independent row sampling

For an orthonormal frame, the total leverage inside a subspace is at most its
dimension. Each draw from a law dominating the leverage scores divided by R
therefore decreases expected rank deficiency by a factor of at least 1/R.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Module Leverage
open scoped Matrix

variable {n r t : ℕ}

private theorem frame_sq (U : Mat n r) (gram : U.transpose * U = 1)
    (x : EuclideanSpace ℝ (Fin r)) :
    ∑ i, (U i ⬝ᵥ x.ofLp)^2 = ‖x‖^2 := by
  have aux : (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    nth_rw 1 [← U.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gram,
      Matrix.one_mulVec]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  exact aux

/-- A subspace of dimension d can carry at most d units of leverage. -/
theorem leverage_in_span (U : Mat n r) (gram : U.transpose * U = 1)
    (W : Submodule ℝ (Fin r → ℝ)) :
    (∑ i, if U i ∈ W then lev U i else 0) ≤ finrank ℝ W := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := W.map e.toLinearMap
  let b := stdOrthonormalBasis ℝ T
  let v (k : Fin (finrank ℝ T)) : EuclideanSpace ℝ (Fin r) := b k
  calc
    _ ≤ ∑ i, ∑ k, (U i ⬝ᵥ (v k).ofLp)^2 := by
      apply sum_le_sum
      intro i _
      split_ifs with h
      · let x : T := ⟨e (U i),Submodule.mem_map_of_mem h⟩
        have eq (k) : inner ℝ (b k) x = U i ⬝ᵥ (v k).ofLp := by
          change inner ℝ (v k) (e (U i)) = _
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rfl
        have ex : ‖x‖^2 = lev U i := by
          change ‖(e (U i) : EuclideanSpace ℝ (Fin r))‖^2 = _
          simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,lev,e]
        have eq' := b.sum_sq_inner_right x
        simp_rw [eq,ex] at eq'
        exact eq'.symm.le
      · exact sum_nonneg fun k _ => sq_nonneg _
    _ = (finrank ℝ T : ℝ) := by
      rw [sum_comm]
      have unit (k) : ‖v k‖ = 1 := b.norm_eq_one k
      simp [frame_sq U gram, unit]
    _ = _ := by rw [show finrank ℝ T = finrank ℝ W from e.finrank_map_eq W]

/-- Span of the rows appearing in an ordered record. -/
def rowSpan (U : Mat n r) (x : Fin t → Fin n) :=
  Submodule.span ℝ (Set.range (fun i => U (x i)))

def deficiency (U : Mat n r) (x : Fin t → Fin n) : ℝ :=
  (r:ℝ) - finrank ℝ (rowSpan U x)

private theorem deficiency_nonneg (U : Mat n r) (x : Fin t → Fin n) :
    0 ≤ deficiency U x := by
  have le := (rowSpan U x).finrank_le
  rw [finrank_pi,Fintype.card_fin] at le
  exact sub_nonneg.mpr (by exact_mod_cast le)

private theorem deficiency_step (U : Mat n r) (x : Fin t → Fin n) (i : Fin n) :
    deficiency U (Fin.cons i x) ≤
      deficiency U x - (if U i ∈ rowSpan U x then 0 else 1) := by
  have le : rowSpan U x ≤ rowSpan U (Fin.cons i x) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨j.succ,by simp⟩
  unfold deficiency
  split_ifs with h
  · have s := Nat.cast_le (α:=ℝ) |>.mpr (Submodule.finrank_mono le)
    linarith
  · have mem : U i ∈ rowSpan U (Fin.cons i x) :=
      Submodule.subset_span ⟨0,by simp⟩
    have lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le (fun h' => h (h' mem)))
    have inc : (finrank ℝ (rowSpan U x):ℝ) + 1 ≤ finrank ℝ (rowSpan U (Fin.cons i x)) :=
      by exact_mod_cast lt
    linarith

variable {p : Fin n → ℝ} {R : ℝ}

/-- Conditional on any current sample, the expected next deficiency contracts. -/
theorem contract_frame (U : Mat n r) (gram : U.transpose * U = 1)
    (hp : ∀ i, 0 ≤ p i) (sum : ∑ i, p i = 1) (hR : 0 < R)
    (dom : ∀ i, lev U i ≤ R * p i) (x : Fin t → Fin n) :
    ∑ i, p i * deficiency U (Fin.cons i x) ≤ (1 - 1/R) * deficiency U x := by
  let hit (i : Fin n) : ℝ := if U i ∈ rowSpan U x then 0 else 1
  have gain : deficiency U x ≤ R * ∑ i, p i * hit i := by
    have h : (∑ i, (lev U i - (if U i ∈ rowSpan U x then lev U i else 0))) ≤
        ∑ i, R * (p i * hit i) := by
      apply sum_le_sum
      intro i _
      unfold hit
      split_ifs
      · simp
      · simpa using dom i
    rw [sum_sub_distrib, sum_lev U gram, ← mul_sum] at h
    unfold deficiency
    linarith only [h, leverage_in_span U gram (rowSpan U x)]
  calc
    _ ≤ ∑ i, p i * (deficiency U x - hit i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (deficiency_step U x i) (hp i)
    _ ≤ _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, sum, one_mul]
      have hg := (div_le_iff₀' hR).mpr gain
      simp only [div_eq_mul_inv] at hg ⊢
      linarith only [hg]

theorem expected_deficiency (U : Mat n r) (gram : U.transpose * U = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hR : 1 ≤ R)
    (dom : ∀ i, lev U i ≤ R * p i) (t : ℕ) :
    ∑ x : Fin t → Fin n, (∏ j, p (x j)) * deficiency U x ≤
      (r:ℝ) * (1 - 1/R)^t := by
  have rp : 0 < R := zero_lt_one.trans_le hR
  have f : 0 ≤ 1-1/R := sub_nonneg.mpr ((div_le_one rp).mpr hR)
  induction t with
  | zero =>
    calc
      _ ≤ ∑ _x : Fin 0 → Fin n, (r:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        simp [deficiency]
      _ = _ := by simp
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => Fin n)
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ x : Fin t → Fin n, (1 - 1/R) * ((∏ j, p (x j)) * deficiency U x) := by
        apply sum_le_sum
        intro x _
        have c := contract_frame U gram hp hs rp dom x
        have h : 0 ≤ ∏ j, p (x j) := prod_nonneg fun _ _ => hp _
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left c h).trans (le_of_eq (by ring)))
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [Fin.prod_univ_succ]
        simp [e,Fin.consEquiv]
        ring
      _ ≤ _ := by
        rw [← mul_sum,pow_succ]
        exact (mul_le_mul_of_nonneg_left ih f).trans (le_of_eq (by ring))

/-- The sampled rows span the full space except on a set of small weight. -/
theorem frame_failure (U : Mat n r) (gram : U.transpose * U = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hR : 1 ≤ R)
    (dom : ∀ i, lev U i ≤ R * p i) (hr : 0 < r) {δ : ℝ} (hd : 0 < δ)
    (ht : R * Real.log (2*r/δ) ≤ (t:ℝ)) :
    (∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then 0 else ∏ j, p (x j)) ≤ δ/2 := by
  have rp : 0 < R := zero_lt_one.trans_le hR
  have f : 0 ≤ 1-1/R := sub_nonneg.mpr ((div_le_one rp).mpr hR)
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  calc
    _ ≤ ∑ x : Fin t → Fin n, (∏ j, p (x j)) * deficiency U x := by
      refine sum_le_sum fun x _ => ?_
      have h : 0 ≤ ∏ j, p (x j) := prod_nonneg fun _ _ => hp _
      split_ifs with full
      · exact mul_nonneg h (deficiency_nonneg U x)
      · have gap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr full)
        rw [finrank_top,finrank_pi,Fintype.card_fin] at gap
        have inc : (finrank ℝ (rowSpan U x):ℝ) + 1 ≤ r := by exact_mod_cast gap
        exact le_mul_of_one_le_right h (by unfold deficiency; linarith)
    _ ≤ (r:ℝ) * (1 - 1/R)^t := expected_deficiency U gram hp hs hR dom t
    _ ≤ (r:ℝ) * Real.exp (-1/R)^t := by
      apply mul_le_mul_of_nonneg_left _ rr.le
      exact pow_le_pow_left₀ f (by rw [neg_div]; linarith [Real.add_one_le_exp (-(1/R))]) t
    _ ≤ (r:ℝ) * Real.exp (-Real.log (2*r/δ)) := by
      rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) rr.le
      field_simp
      linarith only [ht]
    _ = _ := by
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      field_simp

end
end MatrixCompletion.Nonadaptive
