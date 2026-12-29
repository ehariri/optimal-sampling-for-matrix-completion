import MatrixCompletion.FrProjectRotation

/-! # Degenerate columns in a four-row rotation chart -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Projective

variable {R : Equiv.Perm (Fin 4)} {X Y : Mat 4 2} {u v a b : ℝ} {j : Fin 2}

private theorem front_nonzero (gx : Rot R X u v) (xs : ∃ i, X i j ≠ 0) :
    X (R 0) j ≠ 0 ∨ X (R 1) j ≠ 0 := by
  by_contra! eq
  obtain ⟨i,hi⟩ := xs
  obtain ⟨k,rfl⟩ := R.surjective i
  apply hi
  fin_cases k
  · exact eq.1
  · exact eq.2
  · exact (gx.2 j).1.trans (by rw [eq.1,eq.2]; ring)
  · exact (gx.2 j).2.trans (by rw [eq.1,eq.2]; ring)

/-- The kernel of a nonzero linear form in dimension two is a line. -/
private theorem on_line {s t x y z w : ℝ} (ne : s ≠ 0 ∨ t ≠ 0)
    (hx : s*x + t*y = 0) (hy : s*z + t*w = 0) : x*w = y*z := by
  rcases ne with h|h
  · apply mul_left_cancel₀ h
    linear_combination w*hx - y*hy
  · apply mul_left_cancel₀ h
    linear_combination x*hy - z*hx

private theorem scale_pair {x y z w : ℝ} (a : x ≠ 0 ∨ y ≠ 0)
    (b : z ≠ 0 ∨ w ≠ 0) (key : x*w = y*z) :
    ∃ t : ℝ, t ≠ 0 ∧ x = z*t ∧ y = w*t := by
  by_cases hz : z = 0
  · have hw := b.resolve_left (not_not.mpr hz)
    have hx : x = 0 := (mul_eq_zero.mp (key.trans (by rw [hz,mul_zero]))).resolve_right hw
    have hy := a.resolve_left (not_not.mpr hx)
    exact ⟨y/w,div_ne_zero hy hw,by rw [hz,hx,zero_mul],(mul_div_cancel₀ _ hw).symm⟩
  have hx : x ≠ 0 := by
    intro h
    have hy := a.resolve_left (not_not.mpr h)
    exact mul_ne_zero hy hz (key.symm.trans (by rw [h,zero_mul]))
  refine ⟨x/z,div_ne_zero hx hz,(mul_div_cancel₀ _ hz).symm,?_⟩
  rw [← mul_div_assoc,eq_div_iff hz,mul_comm w,key]

/-- For fixed rotation and support, a nonregular column has only one
possible direction. -/
theorem same_bad (gx : Rot R X u v) (gy : Rot R Y u v) (np : u ≠ -1)
    (xs : ∃ i, X i j ≠ 0) (ys : ∃ i, Y i j ≠ 0)
    (supp_eq : supp X = supp Y) (x : ¬ regular R X j) (y : ¬ regular R Y j) :
    same R X Y j := by
  have both (i) : X (R i) j ≠ 0 ↔ Y (R i) j ≠ 0 := by
    rw [←mem_supp,←mem_supp,supp_eq]
  have key : X (R 0) j * Y (R 1) j = X (R 1) j * Y (R 0) j := by
    by_cases nz : ∀ i, X (R i) j ≠ 0
    · have ex : X (R 1) j + X (R 3) j = 0 := by
        by_contra e
        exact x ⟨nz,e⟩
      have ey : Y (R 1) j + Y (R 3) j = 0 := by
        by_contra e
        exact y ⟨fun i => (both i).mp (nz i),e⟩
      apply on_line (s:=v) (t:=u+1) (Or.inr (by intro h; apply np; linarith))
      · linear_combination ex - (gx.2 j).2
      · linear_combination ey - (gy.2 j).2
    push Not at nz
    obtain ⟨i,ex⟩ := nz
    have ey : Y (R i) j = 0 := by
      by_contra e
      exact (both i).mpr e ex
    fin_cases i
    · change X (R 0) j = 0 at ex
      change Y (R 0) j = 0 at ey
      rw [ex,ey,zero_mul,mul_zero]
    · change X (R 1) j = 0 at ex
      change Y (R 1) j = 0 at ey
      rw [ex,ey,zero_mul,mul_zero]
    · have hu : u ≠ 0 ∨ -v ≠ 0 := by
        by_contra! h
        have hv : v = 0 := neg_eq_zero.mp h.2
        have c := gx.1
        norm_num [h.1,hv] at c
      change X (R 2) j = 0 at ex
      change Y (R 2) j = 0 at ey
      apply on_line hu
      · linear_combination ex - (gx.2 j).1
      · linear_combination ey - (gy.2 j).1
    · have hv : v ≠ 0 ∨ u ≠ 0 := by
        by_contra! h
        have c := gx.1
        norm_num [h.1,h.2] at c
      change X (R 3) j = 0 at ex
      change Y (R 3) j = 0 at ey
      apply on_line hv
      · linear_combination ex - (gx.2 j).2
      · linear_combination ey - (gy.2 j).2
  obtain ⟨w,hw,e₀,e₁⟩ := scale_pair (front_nonzero gx xs) (front_nonzero gy ys) key
  refine ⟨w,hw,fun i => ?_⟩
  fin_cases i
  · exact e₀
  · exact e₁
  · change X (R 2) j = Y (R 2) j * w
    exact (gx.2 j).1.trans (by rw [e₀,e₁,(gy.2 j).1]; ring)
  · change X (R 3) j = Y (R 3) j * w
    exact (gx.2 j).2.trans (by rw [e₀,e₁,(gy.2 j).2]; ring)

/-- A nonzero projective column fixes the rotation in its chart. -/
theorem rot_unique (gx : Rot R X u v) (gy : Rot R Y a b)
    (xs : ∃ i, X i j ≠ 0) (h : same R X Y j) : u = a ∧ v = b := by
  obtain ⟨w,_,hw⟩ := h
  have e₀ : (u-a)*X (R 0) j - (v-b)*X (R 1) j = 0 := by
    have t : X (R 2) j = a*X (R 0) j - b*X (R 1) j := by
      rw [hw 2,hw 0,hw 1,(gy.2 j).1]
      ring
    linear_combination t - (gx.2 j).1
  have e₁ : (v-b)*X (R 0) j + (u-a)*X (R 1) j = 0 := by
    have t : X (R 3) j = b*X (R 0) j + a*X (R 1) j := by
      rw [hw 3,hw 0,hw 1,(gy.2 j).2]
      ring
    linear_combination t - (gx.2 j).2
  have pos : X (R 0) j ^ 2 + X (R 1) j ^ 2 ≠ 0 := by
    rcases front_nonzero gx xs with h|h <;> positivity
  constructor
  · apply mul_right_cancel₀ pos
    linear_combination X (R 0) j * e₀ + X (R 1) j * e₁
  · apply mul_right_cancel₀ pos
    linear_combination X (R 0) j * e₁ - X (R 1) j * e₀

end
end MatrixCompletion.Nonadaptive.Four
