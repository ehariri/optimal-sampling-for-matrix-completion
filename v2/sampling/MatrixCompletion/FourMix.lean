import MatrixCompletion.FourMixBase

/-! # Injective simultaneous perturbation of two projective columns

For a finite set of normalized rank-two matrices there is a common scale
above which the two mixing parameters keep different targets disjoint.
This uses continuity only for finitely many scalar minors.
-/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Leverage Projective Topology Filter Matrix
variable {n : ℕ} {X Y : Mat n 2} {w v : Fin 2 → ℝ}

private def twist (w : Fin 2 → ℝ) : Mat 2 2 :=
  Matrix.of fun i j => if i = j then w j else 1

private theorem mix_eq (X : Mat n 2) (w : Fin 2 → ℝ) : mix X w = X * twist w := by
  ext i j
  fin_cases j <;> simp [mix,twist, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem mix_prof (S : CompactSVD X 2) (hw : ∀ j, 1 < |w j|) :
    ∃ T : CompactSVD (mix X w) 2, scores T = scores S := by
  have unit : IsUnit (twist w) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_fin_two, isUnit_iff_ne_zero, sub_ne_zero]
    have big := one_lt_mul_of_lt_of_le (hw 0) (hw 1).le
    have ne : w 0 * w 1 ≠ 1 := fun h => by rw [← abs_mul,h,abs_one] at big; exact lt_irrefl _ big
    simpa [twist] using ne
  have e : mix X w = S.U * (diagonal S.σ * S.V.transpose * twist w) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← S.reconstruct, mix_eq]
  have eq : scores S = (lev S.U, fun _ => 1) := Prod.ext rfl (saturated_right S)
  rw [e,eq]
  exact full_scores S.orthU (((sigma_unit S).mul
    (Matrix.isUnit_of_right_inverse S.orthV)).mul unit)

private theorem fixed_inj (S : CompactSVD X 2)
    (eq : normal (mix X w) = normal (mix X v)) : w = v := by
  let D := diagonal S.σ * S.V.transpose
  have unit : IsUnit D := (sigma_unit S).mul (Matrix.isUnit_of_right_inverse S.orthV)
  have left : D⁻¹ * S.U.transpose * X = 1 := by
    have key : S.U.transpose * X = D := by
      conv_lhs => rhs; rw [S.reconstruct]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S.orthU,Matrix.one_mul]
    rw [Matrix.mul_assoc,key,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)]
  let a (u : Fin 2 → ℝ) (j : Fin 2) := (anchor (mix X u) j)⁻¹
  have norm (u : Fin 2 → ℝ) : normal (mix X u) = X * (twist u * diagonal (a u)) := by
    rw [← Matrix.mul_assoc,← mix_eq]
    ext i j
    exact (Matrix.mul_diagonal (a u) (mix X u) i j).symm
  rw [norm,norm] at eq
  have can := congrArg (fun A : Mat n 2 => D⁻¹ * S.U.transpose * A) eq
  simp only [← Matrix.mul_assoc,left,Matrix.one_mul] at can
  funext j
  have diff : 1-j ≠ j := by fin_cases j <;> decide
  have line := congrFun (congrFun can (1-j)) j
  have same : a w j = a v j := by simpa [twist,diff] using line
  have diag := congrFun (congrFun can j) j
  simp only [Matrix.mul_diagonal,twist,of_apply,if_true,same] at diag
  exact mul_right_cancel₀ (inv_ne_zero (anchor_ne (mix X v) j)) diag

private theorem from_minors (S : CompactSVD X 2) (T : CompactSVD Y 2)
    (hx : normal X = X) (hy : normal Y = Y)
    (same : ∀ i k j, X i j * Y k j = X k j * Y i j) : X = Y := by
  have column (j : Fin 2) : ∃ t : ℝ, t ≠ 0 ∧ ∀ i, X i j = Y i j * t := by
    obtain ⟨k,hk⟩ := col_nonzero T j
    have xk : X k j ≠ 0 := by
      obtain ⟨i,hi⟩ := col_nonzero S j
      intro bad
      exact mul_ne_zero hi hk ((same i k j).trans (by rw [bad,zero_mul]))
    refine ⟨X k j / Y k j, div_ne_zero xk hk, fun i => ?_⟩
    rw [← mul_div_assoc,eq_div_iff hk,same,mul_comm (X k j)]
  choose g gn h using column
  have e : X = stretch Y g := by ext i j; exact h j i
  exact hx.symm.trans ((congrArg normal e).trans ((normal_stretch Y gn).trans hy))

private def nearCol (X : Mat n 2) (i : Fin n) (j : Fin 2) (u : ℝ) :=
  X i j + X i (1-j) * u

private theorem nearCol_eq (X : Mat n 2) (i : Fin n) (j : Fin 2)
    (hu : w j ≠ 0) :
    nearCol X i j (w j)⁻¹ = mix X w i j * (w j)⁻¹ := by
  simp only [nearCol,mix,of_apply,add_mul,mul_inv_cancel_right₀ hu]

private theorem cross_mix (hw : ∀ j, w j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (eq : normal (mix X w) = normal (mix Y v)) (i k : Fin n) (j : Fin 2) :
    nearCol X i j (w j)⁻¹ * nearCol Y k j (v j)⁻¹ -
    nearCol X k j (w j)⁻¹ * nearCol Y i j (v j)⁻¹ = 0 := by
  have e (l : Fin n) := congrFun (congrFun eq l) j
  simp only [normal,stretch_apply] at e
  have ec : mix X w i j * mix Y v k j = mix X w k j * mix Y v i j := by
    apply mul_right_cancel₀ (inv_ne_zero (anchor_ne (mix X w) j))
    linear_combination mix Y v k j * e i - mix Y v i j * e k
  simp only [nearCol_eq _ _ _ (hw j),nearCol_eq _ _ _ (hv j)]
  linear_combination (w j)⁻¹ * (v j)⁻¹ * ec

private theorem persistence (F : Finset (Mat n 2)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ X ∈ F, ∀ Y ∈ F, ∀ i k j,
      (X i j ≠ 0 → nearCol X i j p.1 ≠ 0) ∧
      (X i j * Y k j ≠ X k j * Y i j →
        nearCol X i j p.1 * nearCol Y k j p.2 -
        nearCol X k j p.1 * nearCol Y i j p.2 ≠ 0) := by
  refine (eventually_all_finite F.finite_toSet).mpr fun X _ =>
    (eventually_all_finite F.finite_toSet).mpr fun Y _ =>
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
  apply Eventually.and
  · by_cases hx : X i j = 0
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have ct : ContinuousAt (fun p : ℝ × ℝ => nearCol X i j p.1) (0,0) := by
      unfold nearCol
      fun_prop
    exact (ct.eventually_ne (y:=0) (by simpa [nearCol] using hx)).mono fun _ h _ => h
  · by_cases hx : X i j * Y k j = X k j * Y i j
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have ct : ContinuousAt (fun p : ℝ × ℝ =>
        nearCol X i j p.1 * nearCol Y k j p.2 -
        nearCol X k j p.1 * nearCol Y i j p.2) (0,0) := by
      unfold nearCol
      fun_prop
    exact (ct.eventually_ne (y:=0) (by simpa [nearCol,sub_ne_zero] using hx)).mono fun _ h _ => h

/-- For large magnitudes the two mixing parameters may be chosen independently.
The perturbed targets have the same score profile, a common row support in
both columns, and no projective collisions across the whole finite pool. -/
theorem mix_far {F : Finset (Mat n 2)} {z : Scores n 2}
    (prof : InProfile 2 z F) (can : ∀ X ∈ F, normal X = X) :
    ∃ M : ℝ, 0 < M ∧
    (∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, M ≤ |w j|) →
      (∃ S : CompactSVD (mix X w) 2, scores S = z) ∧
      ∀ i j, mix X w i j ≠ 0 ↔ X i j ≠ 0 ∨ X i (1-j) ≠ 0) ∧
    ∀ X ∈ F, ∀ Y ∈ F, ∀ w v : Fin 2 → ℝ, (∀ j, M ≤ |w j|) →
      (∀ j, M ≤ |v j|) → normal (mix X w) = normal (mix Y v) → X = Y ∧ w = v := by
  obtain ⟨ε,ep,keep⟩ := Metric.eventually_nhds_iff.mp (persistence F)
  let M := ε⁻¹ + 1
  have big : 1 < M := lt_add_of_pos_left _ (inv_pos.mpr ep)
  have mp : 0 < M := zero_lt_one.trans big
  have small (x : ℝ) (hx : M ≤ |x|) : |x⁻¹| < ε := by
    rw [abs_inv]
    exact inv_lt_of_inv_lt₀ ep ((lt_add_one (ε⁻¹)).trans_le hx)
  have near (u v : ℝ) (hu : M ≤ |u|) (hv : M ≤ |v|) :
      dist (u⁻¹,v⁻¹) (0,0) < ε := by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using
      And.intro (small u hu) (small v hv)
  refine ⟨M,mp,?_,?_⟩
  · intro X hx w hw
    obtain ⟨S,eq⟩ := prof _ hx
    obtain ⟨T,ht⟩ := mix_prof S (w:=w) (fun j => big.trans_le (hw j))
    refine ⟨⟨T,ht.trans eq⟩,fun i j => ?_⟩
    by_cases h : X i j = 0
    · simp [mix,h]
    have ok := (keep (near _ _ (hw j) (hw j)) X hx X hx i i j).1 h
    have nz : w j ≠ 0 := abs_pos.mp (mp.trans_le (hw j))
    change nearCol X i j (w j)⁻¹ ≠ 0 at ok
    rw [nearCol_eq _ _ _ nz] at ok
    exact iff_of_true (left_ne_zero_of_mul ok) (Or.inl h)
  · intro X hx Y hy w v hw hv eq
    obtain ⟨S,_⟩ := prof _ hx
    obtain ⟨T,_⟩ := prof _ hy
    have cw : ∀ j, w j ≠ 0 := fun j => abs_pos.mp (mp.trans_le (hw j))
    have cv : ∀ j, v j ≠ 0 := fun j => abs_pos.mp (mp.trans_le (hv j))
    have same : X = Y := by
      apply from_minors S T (can _ hx) (can _ hy)
      intro i k j
      by_contra h
      exact (keep (near _ _ (hw j) (hv j)) X hx Y hy i k j).2 h (cross_mix cw cv eq i k j)
    subst Y
    exact ⟨rfl,fixed_inj S eq⟩

end
end MatrixCompletion.Nonadaptive.Four
