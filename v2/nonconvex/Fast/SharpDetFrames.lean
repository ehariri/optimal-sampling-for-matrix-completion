import Fast.SharpDetBase

/-!
# Lifting normalized tests to data-dependent singular spaces

The frame selected from the actual input has a fixed representation
in the true frame plus a remainder. The coefficient map in that
representation has norm at most 1.04. Each coordinate has its own
normalization, but one square-root dimension bound suffices to handle
the change of input and the leakage of both numerical support bases.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison ContinuousLinearMap
open scoped InnerProduct RealInnerProductSpace
noncomputable section
namespace Fast.SharpDet

variable {n r q l K : ℕ} {A : MatrixCompletion.Mat n r}
    {b : Entry n ≃ Entry n} {w : Entry n → ℝ}
    {U : Numerics.Block n q} {V : Numerics.Block n l}
    {m η Δ γ : ℝ} {B : Fin K → Sq (2*n)}

theorem scale_sq (A : MatrixCompletion.Mat n r) (i : Fin n) :
    scale A i ^ 2 = max (1/(n:ℝ)) (∑ j, A i j ^ 2) := by
  exact Real.sq_sqrt (le_max_of_le_left (by positivity))

theorem scale_floor (A : MatrixCompletion.Mat n r) (i : Fin n) :
    1 ≤ Real.sqrt n * scale A i := by
  have hn : 0 < n := Nat.zero_le i.val |>.trans_lt i.isLt
  have h₁ : 1 / Real.sqrt n ≤ scale A i := by
    rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h₁

theorem scale_pos (A : MatrixCompletion.Mat n r) (i : Fin n) : 0 < scale A i :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (scale_floor A i)) (Real.sqrt_nonneg _)

theorem true_frame (A : MatrixCompletion.Mat n r) (i : Fin n) :
    ‖(coord i).comp (frame A)‖ ≤ scale A i := by
  apply opNorm_le_bound _ (scale_pos A i).le
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (scale_pos A i).le (norm_nonneg _))
  rw [Real.norm_eq_abs, sq_abs, mul_pow, scale_sq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => x j)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem right_contract {a b : ℕ} (F : Row a →L[ℝ] ℝ)
    {T : Numerics.Block a b} (hT : ‖T‖ ≤ 1) : ‖F.comp T‖ ≤ ‖F‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)

theorem compare_bound (s : Side b w m η Δ B (frame A) U) (hc : ‖s.combine‖ ≤ 1)
    (i : Fin n) : ‖(coord i).comp s.d.compare‖ ≤ scale A i * (1 + 4/100) := by
  have hd := Frames.coefficient_bound
    (Frames.representation s.d.true_range s.d.eigen s.d.inverse)
    s.d.true_iso s.d.selected_iso.norm s.d.threshold
  rw [Dilation.compare, s.source, ← comp_assoc, ← comp_assoc (coord i) (frame A)]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul ((right_contract _ hc).trans (true_frame A i))
      ((right_bound s.d.combine _).trans
        (hd.trans (by linarith only [s.d.small])))
      (norm_nonneg _) (scale_pos A i).le)

theorem coordinate_mass (s : Side b w m η Δ B (frame A) U)
    (h : TestBudget w m (Real.sqrt n) η K) (hb : Coeff η B) (i : Fin n)
    (hf : Forest η B ((1/scale A i : ℝ) • ((coord i).comp s.d.side)) s.d.W)
    (j : ℕ) :
    Frames.mass ((coord i).comp s.d.side) s.d.B₀ s.d.W j ≤ 17*η*scale A i := by
  have hm := scale_pos A i
  have hp : ‖(1/scale A i : ℝ) • ((coord i).comp s.d.side)‖ ≤ Real.sqrt n := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/scale A i)
      ((right_contract _ s.d.restrict).trans (coord_norm i))).trans
        ((div_le_iff₀ hm).mpr (scale_floor A i))
  have he := h.mass_bound hb hf hp s.d.true_iso j
  rw [mass_smul _ _ _ _ (by positivity : (0:ℝ) ≤ 1/scale A i), one_div, inv_mul_eq_div] at he
  rw [s.reference]
  exact (div_le_iff₀ hm).mp he

theorem frame_test (s : Side b w m η Δ B (frame A) U)
    (h : TestBudget w m (Real.sqrt n) η K) (hb : Coeff η B) (hc : ‖s.combine‖ ≤ 1)
    (hΔ : Real.sqrt n * Δ ≤ η) (i : Fin n)
    (hf : Forest η B ((1/scale A i : ℝ) • ((coord i).comp s.d.side)) s.d.W) :
    ‖(coord i).comp U‖ ≤ 3/2 * scale A i := by
  have hm := scale_pos A i
  have hd := (norm_nonneg _).trans s.perturb
  have ht := s.d.test (Δ := Δ) (coord i) (by rw [s.reference]; exact s.perturb)
    (coordinate_mass s h hb i hf)
  have h₁ : ‖coord i‖ * Δ ≤ η * scale A i := by
    linarith only [mul_le_mul_of_nonneg_right ((coord_norm i).trans (scale_floor A i)) hd,
      mul_le_mul_of_nonneg_right hΔ hm.le]
  have h₂ : ‖(coord i).comp (s.d.extracted - s.d.compare)‖ ≤
      22*η*scale A i * (1+4/100) := by
    have he := h.η_pos
    exact ht.trans (mul_le_mul (by linarith only [h₁]) (by linarith only [s.d.small])
      (by positivity) (by positivity))
  rw [comp_sub, s.basis] at h₂
  apply (norm_le_norm_sub_add ((coord i).comp U) ((coord i).comp s.d.compare)).trans
  linarith only [h₂,compare_bound s hc i, mul_le_mul_of_nonneg_right h.small hm.le,hm]

theorem transfer (hu : Ortho U) (hv : Ortho V)
    (hl : ‖(off U).comp V‖ ≤ γ) (hγ : Real.sqrt n * γ ≤ 1/2)
    (i : Fin n) (ht : ‖(coord i).comp U‖ ≤ 3/2 * scale A i) :
    ‖(coord i).comp V‖ ≤ 2 * scale A i := by
  have hm := scale_pos A i
  have hg := (norm_nonneg _).trans hl
  have h₁ : ‖(coord i).comp ((off U).comp V)‖ ≤ γ :=
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (coord_norm i))).trans hl
  have h₂ : ‖((coord i).comp U).comp ((U†).comp V)‖ ≤ 3/2 * scale A i :=
    (right_contract _ ((left_bound hu.dual _).trans hv.norm)).trans ht
  have he : (coord i).comp V = (coord i).comp ((off U).comp V) +
      ((coord i).comp U).comp ((U†).comp V) := by
    rw [split, comp_sub, comp_assoc (coord i) U, sub_add_cancel]
  rw [he]
  apply (norm_add_le _ _).trans
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (scale_floor A i) hg,
    mul_le_mul_of_nonneg_right hγ hm.le]

theorem leverage_of_range {X : Mat n} (hv : Ortho V)
    (hr : spanAt b X ≤ LinearMap.range V.toLinearMap)
    (h : ∀ i, ‖(coord i).comp V‖ ≤ 2 * scale A i) : Leverage A b X := by
  intro z hz hunit i
  obtain ⟨y, hy⟩ := hr hz
  change V y = z at hy
  have hu : ‖y‖ = 1 := by rw [← hv y, hy, hunit]
  have he : |z i| ≤ 2 * scale A i := by
    have h' := ((coord i).comp V).le_of_opNorm_le (h i) y
    rw [comp_apply, hy, hu, mul_one, Real.norm_eq_abs] at h'
    exact h'
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq ?_
  rw [mul_pow, scale_sq]
  ring

theorem leverage_columns {X : Mat n} {T : Numerics.Block l n}
    (hv : Ortho V) (he : action X = V.comp T)
    (h : ∀ i, ‖(coord i).comp V‖ ≤ 2 * scale A i) :
    Leverage A (cols n) X := by
  apply leverage_of_range hv _ h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← action_col, he]
  exact ⟨_,rfl⟩

theorem leverage_rows {X : Mat n} {T : Numerics.Block l n}
    (hv : Ortho V) (he : (action X)† = V.comp T)
    (h : ∀ i, ‖(coord i).comp V‖ ≤ 2 * scale A i) :
    Leverage A (rows n) X := by
  apply leverage_of_range hv _ h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← action_row, he]
  exact ⟨_,rfl⟩

/-- One side of the actual numerical supports at any stage for which
the reference coefficients pass the tree and coordinate tests. -/
theorem support_test (s : Side b w m η Δ B (frame A) U)
    (h : TestBudget w m (Real.sqrt n) η K) (hb : Coeff η B) (hc : ‖s.combine‖ ≤ 1)
    (hΔ : Real.sqrt n * Δ ≤ η)
    (hf : ∀ i, Forest η B ((1/scale A i : ℝ) • ((coord i).comp s.d.side)) s.d.W)
    (hv : Ortho V) (hl : ‖(off U).comp V‖ ≤ Δ)
    (i : Fin n) : ‖(coord i).comp V‖ ≤ 2 * scale A i :=
  transfer s.iso hv hl (hΔ.trans (h.small.trans (by norm_num))) i
    (frame_test s h hb hc hΔ i (hf i))

end Fast.SharpDet

