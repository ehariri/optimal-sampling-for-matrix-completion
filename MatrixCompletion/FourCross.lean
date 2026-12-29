import MatrixCompletion.FourLabels

/-! # Recovering a mixed two-row ratio from its observation and auxiliary label -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {X Y : Mat n 2} {Ω : Sample n 2} {w v : Fin 2 → ℝ}
  {a b : Fin n} {j : Fin 2}

private theorem observed_ratio (ha : (a,j) ∈ Ω) (hb : (b,j) ∈ Ω)
    (eq : obs Ω X = obs Ω Y) : X b j / X a j = Y b j / Y a j := by
  have read (Z : Mat n 2) : obs Ω Z b j / obs Ω Z a j = Z b j / Z a j := by
    unfold obs normal
    rw [stretch_apply,stretch_apply,mul_div_mul_right _ _ (inv_ne_zero (anchor_ne _ _))]
    simp [sampleProj,ha,hb]
  rw [← read X,eq,read Y]

private theorem cross_of_diff (ha : (a,j) ∈ Ω) (hb : (b,j) ∈ Ω)
    (p : Preserves X w) (q : Preserves Y v) (eq : obs Ω X = obs Ω Y)
    (xa : X a j ≠ 0) (ya : Y a j ≠ 0) (d : diff a b j X w = diff a b j Y v) :
    mix X w b j * mix Y v a j = mix Y v b j * mix X w a j := by
  unfold diff at d
  rw [observed_ratio ha hb eq,sub_left_inj] at d
  exact (div_eq_div_iff ((p a j).mpr (.inl xa)) ((q a j).mpr (.inl ya))).mp d

private theorem eq_of_sign {x y u v : ℝ}
    (sq : (x*v)^2 = (u*y)^2)
    (sign : (if 0 ≤ x*y then (1:ℝ) else -1) = (if 0 ≤ u*v then 1 else -1)) :
    y*u = v*x := by
  have h : 0 ≤ (x*v)*(u*y) := by
    rw [show x*v*(u*y) = x*y*(u*v) by ring]
    split_ifs at sign with a b b
    · exact mul_nonneg a b
    · norm_num at sign
    · norm_num at sign
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp a).le (not_le.mp b).le
  rw [mul_comm y,mul_comm v]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact e.symm
  · rw [e] at h ⊢
    nlinarith only [h,sq_nonneg (u*y)]

/-- Equality of the observed projective pair and the label forces
equal mixed directions, including the all-zero observed pair. -/
theorem label_cross (S : CompactSVD X 2) (T : CompactSVD Y 2)
    (same : scores S = scores T) (sup : supp X = supp Y)
    (ha : (a,j) ∈ Ω) (hb : (b,j) ∈ Ω) (p : Preserves X w) (q : Preserves Y v)
    (eq : obs Ω X = obs Ω Y) (d : label a b j X w = label a b j Y v) :
    mix X w b j * mix Y v a j = mix Y v b j * mix X w a j := by
  have same_nz (i : Fin n) : X i j ≠ 0 ↔ Y i j ≠ 0 := by
    rw [← mem_supp,sup,mem_supp]
  by_cases xa : X a j ≠ 0
  · have ya := (same_nz a).mp xa
    rw [label,label,if_pos xa,if_pos ya] at d
    exact cross_of_diff ha hb p q eq xa ya d
  have ya := mt (same_nz a).mpr xa
  rw [label,label,if_neg xa,if_neg ya] at d
  by_cases xb : X b j ≠ 0
  · have yb := (same_nz b).mp xb
    rw [if_pos xb,if_pos yb] at d
    rw [mul_comm,mul_comm (mix Y v b j)]
    exact (cross_of_diff hb ha p q eq xb yb d).symm
  have yb := mt (same_nz b).mpr xb
  rw [if_neg xb,if_neg yb] at d
  push_neg at xa xb ya yb
  have ne : j ≠ 1-j := by fin_cases j <;> decide
  simp only [mix,Matrix.of_apply,xa,xb,ya,yb,zero_mul,zero_add]
  exact eq_of_sign (zero_pair S T same ne xa xb ya yb) d

end
end MatrixCompletion.Nonadaptive.Four
