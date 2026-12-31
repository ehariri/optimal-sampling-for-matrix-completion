import Fast.ComparisonCFC

/-!
# Rescaling the spectral filter and identifying the analytical response

Here H is the norm-one-scale response on the same operators used in the
power method. The Lipschitz estimate follows from the mixed-coordinate
Frobenius estimate with one conversion back to operator norm.
-/

open Fast.Recovery Fast.Numerics Fast.Gevrey Fast.Isometry ContinuousLinearMap
open scoped Matrix Matrix.Norms.Frobenius InnerProduct RealInnerProductSpace
noncomputable section
namespace Fast.Comparison.Spectral
variable {n q : ℕ} {a : ℝ} {X : Mat n} {Y : Sq n}

def H (Y : Sq n) : Sq n := action (filter 1 (entries Y))

theorem scale_action (a : ℝ) (X : Mat n) : action (a • X) = a • action X := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change ⟪a • row X i, z⟫ = a * ⟪row X i, z⟫
  exact real_inner_smul_left _ _ _

theorem scale_dilation (a : ℝ) (X : Mat n) : dil (a • X) = a • dil X := by
  ext i j
  cases i <;> cases j <;> simp [dil]

def rescale (a : ℝ) (A : DiagData (Idx n)) : DiagData (Idx n) :=
  { A with d := a • A.d }

theorem rescale_base (a : ℝ) (A : DiagData (Idx n)) :
    (rescale a A).base = a • A.base := by
  simp only [DiagData.base, rescale, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem rescale_filtered (ha : 0 < a) (A : DiagData (Idx n)) :
    (rescale a A).filtered a = a • A.filtered 1 := by
  have hr : response a ∘ (a • A.d) = a • (response 1 ∘ A.d) := by
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Gevrey.response,
      mul_div_cancel_left₀ _ ha.ne', div_one, one_mul]
  simp only [DiagData.filtered, rescale, hr, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem scale_filter (ha : 0 < a) (X : Mat n) :
    filter a (a • X) = a • filter 1 X := by
  have he : (eigensystem (a • X)).base = (rescale a (eigensystem X)).base := by
    rw [rescale_base, eigensystem_base, eigensystem_base, scale_dilation]
  apply dil_injective
  rw [← eigensystem_output ha, unique_response ha he, rescale_filtered ha,
    eigensystem_output zero_lt_one, scale_dilation]

theorem filter_target (ha : 0 < a) (hX : action X = a • Y) :
    action (filter a X) = a • H Y := by
  have he : X = a • entries Y := by
    apply action_injective
    rw [scale_action, action_entries, hX]
  rw [he, scale_filter ha, scale_action]; rfl

theorem filter_lipschitz (ha : 0 < a) (X Z : Mat n) :
    ‖filter a X - filter a Z‖ ≤ kernelConstant * ‖X-Z‖ := by
  have hk := zero_le_one.trans kernel_spec.1
  have h := (eigensystem X).lipschitz (eigensystem Z) ha hk (kernel_spec.2 a ha).1
  rw [eigensystem_base, eigensystem_base, eigensystem_output ha, eigensystem_output ha,
    ← dil_sub, ← dil_sub] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, dil_norm_sq, dil_norm_sq] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [hs]

theorem H_lipschitz (X Z : Sq n) :
    ‖H X - H Z‖ ≤ kernelConstant * Real.sqrt n * ‖X-Z‖ := by
  have ht := matrix_norm_bound (entries X) (entries Z)
  rw [action_entries, action_entries] at ht
  unfold H
  rw [← action_sub, mul_assoc]
  exact (op_le _).trans ((filter_lipschitz zero_lt_one _ _).trans
    (mul_le_mul_of_nonneg_left ht (zero_le_one.trans kernel_spec.1)))


private theorem off_columns {U : Numerics.Block n q} (hu : Ortho U) :
    (off U).comp U = 0 := by
  rw [off, sub_comp, id_comp, onto, comp_assoc, hu.gram, comp_id, sub_self]

private def replaceLow (u : Plus Y q) (Z : Sq n)
    (hl : (off u.U).comp Z = Z) (hr : Z.comp (off u.V) = Z)
    (hz : ‖Z‖ ≤ 1/4) : Plus (u.toBand.top + Z) q where
  U := u.U
  V := u.V
  S := u.S
  left := u.left
  right := u.right
  symmetric := u.symmetric
  forward := by
    have h : Z.comp u.V = 0 := by
      rw [← hr, comp_assoc, off_columns u.right, comp_zero]
    rw [add_comp, h, add_zero, Band.top, comp_assoc, u.right.gram, comp_id]
  backward := by
    have h : (Z†).comp u.U = 0 := by
      rw [← hl, adjoint_comp, off_adjoint, comp_assoc, off_columns u.left, comp_zero]
    rw [map_add, add_comp, h, add_zero, Band.top, adjoint_comp, adjoint_comp, adjoint_adjoint,
      u.symmetric, comp_assoc, comp_assoc, u.left.gram, comp_id]
  R := u.R
  inv := u.inv
  inverse_bound := u.inverse_bound
  tail := by
    change ‖u.toBand.top + Z - u.toBand.top‖ ≤ _
    rwa [add_sub_cancel_left]

private def keepTop (u : Plus Y q) : Plus u.toBand.top q where
  U := u.U
  V := u.V
  S := u.S
  left := u.left
  right := u.right
  symmetric := u.symmetric
  forward := by rw [Band.top, comp_assoc, u.right.gram, comp_id]
  backward := by
    rw [Band.top, adjoint_comp, adjoint_comp, adjoint_adjoint,
      u.symmetric, comp_assoc, comp_assoc, u.left.gram, comp_id]
  R := u.R
  inv := u.inv
  inverse_bound := u.inverse_bound
  tail := by
    change ‖u.toBand.top - u.toBand.top‖ ≤ _
    rw [sub_self, norm_zero]
    norm_num

private theorem mixed_zero (u : Plus Y q) (Z : Sq n)
    (hl : (off u.U).comp Z = Z) (hr : Z.comp (off u.V) = Z)
    (A : DiagData (Idx n)) {j : Idx n}
    (hj : 1/4 < |(eigensystem (entries Y)).d j|) (i : Idx n) :
    A.mixed (eigensystem (entries Y)) (dil (entries Z)) i j = 0 := by
  let B := eigensystem (entries Y)
  have h : diagonalizes B (entries Y) B.d := (eigensystem_base _).symm
  obtain ⟨h₁,h₂⟩ := high u zero_lt_one (by rw [action_entries, one_smul]) h hj
  have hz (k : Idx n) : (dil (entries Z) * B.U) k j = 0 := by
    cases k with
    | inl k => rw [dil_left, action_entries, ← hr, comp_apply, h₂, map_zero]; rfl
    | inr k =>
      rw [dil_right, action_entries, ← hl, adjoint_comp, off_adjoint, comp_apply, h₁, map_zero]
      rfl
  change A.mixed B _ _ _ = 0
  rw [DiagData.mixed, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hz, mul_zero]

theorem H_ignores (u : Plus Y q) (Z : Sq n)
    (hl : (off u.U).comp Z = Z) (hr : Z.comp (off u.V) = Z)
    (hz : ‖Z‖ ≤ 1/4) : H (u.toBand.top + Z) = H u.toBand.top := by
  let X := entries (u.toBand.top + Z)
  let W := entries u.toBand.top
  let A := eigensystem X
  let B := eigensystem W
  have he : A.base - B.base = dil (entries Z) := by
    have hd : X-W = entries Z := by
      apply action_injective
      unfold X W
      rw [action_sub, action_entries, action_entries, action_entries, add_sub_cancel_left]
    rw [show A.base = dil X from eigensystem_base _, show B.base = dil W from eigensystem_base _,
      ← dil_sub, hd]
  have hv : A.mixed B (A.filtered 1 - B.filtered 1) = 0 := by
    ext i j
    rw [A.mixed_output B zero_lt_one, he, Matrix.zero_apply]
    rcases lt_or_ge (1/4) |B.d j| with hj | hj
    · rw [show A.mixed B (dil (entries Z)) i j = 0 from
        mixed_zero (keepTop u) Z hl hr A hj i, mul_zero]
    rcases lt_or_ge (1/4) |A.d i| with hi | hi
    · have ht : (A.mixed B (dil (entries Z)))ᵀ = B.mixed A (dil (entries Z)) := by
        rw [DiagData.mixed, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, dil_transpose, DiagData.mixed, Matrix.mul_assoc]
      have ht' : A.mixed B (dil (entries Z)) i j = B.mixed A (dil (entries Z)) j i :=
        congrArg (fun K : Full n => K j i) ht
      rw [ht', show B.mixed A (dil (entries Z)) j i = 0 from
        mixed_zero (replaceLow u Z hl hr hz) Z hl hr B hi j, mul_zero]
    rw [kernel, div_one, div_one, secant_low (by linarith only [hi]) (by linarith only [hj]), zero_mul]
  have hd : A.filtered 1 = B.filtered 1 := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← A.frob_mixed B, hv, norm_zero]
  unfold A B at hd
  rw [eigensystem_output zero_lt_one, eigensystem_output zero_lt_one] at hd
  exact congrArg action (dil_injective hd)

theorem H_laws {L : ℝ} (hL : kernelConstant * Real.sqrt n ≤ L) : FilterLaws (H (n := n)) L where
  nonneg := (mul_nonneg (zero_le_one.trans kernel_spec.1) (Real.sqrt_nonneg _)).trans hL
  lip := fun X Z => (H_lipschitz X Z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  ignores := H_ignores

end Fast.Comparison.Spectral

