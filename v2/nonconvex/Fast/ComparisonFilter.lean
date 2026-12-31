import Fast.ComparisonEvent
import Fast.GevreyMatrix

/-!
# Frobenius estimates in physical coordinates

A symmetric dilation costs exactly a factor of √2 in Frobenius norm.
The response and derivative below are specified by their spectral
formulas, and the norm estimates are consequences of the scalar kernel
bounds. No perturbation gap is imposed on the chosen eigenbasis.
-/

open Fast.Recovery Fast.Numerics Fast.Gevrey ContinuousLinearMap
open scoped Matrix Matrix.Norms.Frobenius InnerProduct RealInnerProductSpace
noncomputable section
namespace Fast.Comparison.Spectral

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Full (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

variable {n q : ℕ} {X Z : Mat n} {a C : ℝ} {Y : Sq n}
    {A : DiagData (Idx n)}

def dil (X : Mat n) : Full n :=
  Matrix.fromBlocks 0 (Isometry.matrix n X) (Isometry.matrix n X)ᵀ 0

theorem dil_sub (X Z : Mat n) : dil (X-Z) = dil X - dil Z := by
  ext i j
  cases i <;> cases j <;> simp [dil]

@[simp] theorem dil_zero : dil (0 : Mat n) = 0 := by
  simpa using dil_sub (0 : Mat n) 0

@[simp] theorem dil_transpose (X : Mat n) : (dil X)ᵀ = dil X := by
  ext i j
  cases i <;> cases j <;> rfl

theorem dil_norm_sq (X : Mat n) : ‖dil X‖^2 = 2 * ‖X‖^2 := by
  rw [frob_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, dil, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply,
    abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add, add_zero, Real.norm_eq_abs, two_mul]
  exact congrArg (_ + ·) (Finset.sum_comm (f := fun i j => |X (j,i)|^2))

theorem dil_norm_le (X : Mat n) : ‖X‖ ≤ ‖dil X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [dil_norm_sq X, sq_nonneg ‖X‖]

theorem dil_injective : Function.Injective (dil (n := n)) := by
  intro X Z hz
  have h := dil_norm_le (X-Z)
  rw [dil_sub, hz, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

def firstPart (A : DiagData (Idx n)) (j : Idx n) : Row n :=
  WithLp.toLp 2 fun i => A.U (Sum.inl i) j

def secondPart (A : DiagData (Idx n)) (j : Idx n) : Row n :=
  WithLp.toLp 2 fun i => A.U (Sum.inr i) j

theorem dil_left (A : DiagData (Idx n)) (X : Mat n) (i : Fin n) (j : Idx n) :
    (dil X * A.U) (Sum.inl i) j = action X (secondPart A j) i := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change _ = ⟪row X i, secondPart A j⟫
  simp only [dil, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.fromBlocks_apply₁₂,
    zero_mul, Finset.sum_const_zero, zero_add, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem dil_right (A : DiagData (Idx n)) (X : Mat n) (i : Fin n) (j : Idx n) :
    (dil X * A.U) (Sum.inr i) j = ((action X)†) (firstPart A j) i := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have he : ((action X)†) (firstPart A j) i = ⟪Fast.Transport.fiber (cols n) X i, firstPart A j⟫ := by
    rw [← action_col, ← adjoint_inner_right, EuclideanSpace.inner_single_left]
    simp
  rw [he]
  simp only [dil, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.fromBlocks_apply₂₂,
    Matrix.transpose_apply, zero_mul, Finset.sum_const_zero, add_zero, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

def diagonalizes (A : DiagData (Idx n)) (X : Mat n) (e : Idx n → ℝ) : Prop :=
  dil X = A.U * Matrix.diagonal e * A.Uᵀ

theorem directions {e : Idx n → ℝ} (h : diagonalizes A X e) (j : Idx n) :
    action X (secondPart A j) = e j • firstPart A j ∧
    ((action X)†) (firstPart A j) = e j • secondPart A j := by
  have he : dil X * A.U = A.U * Matrix.diagonal e := by
    rw [h, Matrix.mul_assoc, A.gram, Matrix.mul_one]
  constructor
  · ext i
    rw [← dil_left, he, Matrix.mul_diagonal]
    exact mul_comm _ _
  · ext i
    rw [← dil_right, he, Matrix.mul_diagonal]
    exact mul_comm _ _


/-- Eigenvectors strictly above the low block belong to the two
selected spaces. No claim is needed on ties at the threshold. -/
theorem high (u : Plus Y q) (ha : 0 < a) (hx : action X = a • Y)
    (hd : diagonalizes A X A.d) {j : Idx n} (hj : a/4 < |A.d j|) :
    off u.U (firstPart A j) = 0 ∧ off u.V (secondPart A j) = 0 := by
  obtain ⟨h₁,h₂⟩ := directions hd j
  rw [hx] at h₁ h₂
  rw [map_smulₛₗ, conj_trivial] at h₂
  let v := firstPart A j
  let w := secondPart A j
  let P := off u.U
  let Q := off u.V
  have he : P.comp (a • Y) = a • (u.toBand.rest.comp Q) := by
    rw [comp_smul, show P.comp Y = u.toBand.rest from u.toBand.left_low, u.toBand.low_right]
  have hf : Q.comp (a • (Y†)) = a • (((Y†).comp P).comp P) := by
    rw [comp_smul, ← u.toBand.reduce_adj, comp_assoc, off_idem u.left]
  have h₃ : |A.d j| * ‖P v‖ ≤ a * (1/4 * ‖Q w‖) := by
    calc
      _ = ‖(P.comp (a • Y)) w‖ := by
        rw [comp_apply, show (a • Y) w = A.d j • v from h₁, map_smul,
          norm_smul, Real.norm_eq_abs]
      _ = a * ‖u.toBand.rest (Q w)‖ := by
        rw [he, smul_apply, comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_opNorm_le _ u.tail _) ha.le
  have h₄ : |A.d j| * ‖Q w‖ ≤ a * (1/4 * ‖P v‖) := by
    calc
      _ = ‖(Q.comp (a • (Y†))) v‖ := by
        rw [comp_apply, show (a • (Y†)) v = A.d j • w from h₂, map_smul,
          norm_smul, Real.norm_eq_abs]
      _ = a * ‖((Y†).comp P) (P v)‖ := by
        rw [hf, smul_apply, comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_of_opNorm_le _ (u.toBand.low_adj.le.trans u.tail) _) ha.le
  have h₅ : ‖P v‖ + ‖Q w‖ ≤ 0 := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_right hj h, h₃, h₄]
  exact ⟨norm_le_zero_iff.mp (by linarith only [h₅, norm_nonneg (Q w)] : ‖P v‖ ≤ 0),
    norm_le_zero_iff.mp (by linarith only [h₅, norm_nonneg (P v)] : ‖Q w‖ ≤ 0)⟩

theorem low_mixed (u : Plus Y q) (ha : 0 < a) (hx : action X = a • Y)
    (hd : diagonalizes A X A.d) (Z : Mat n) {j : Idx n} (hj : a/4 < |A.d j|) (i : Idx n) :
    A.mixed A (dil (normal u.U u.V Z)) i j = 0 := by
  obtain ⟨hl, hr⟩ := high u ha hx hd hj
  have hz (k : Idx n) : (dil (normal u.U u.V Z) * A.U) k j = 0 := by
    cases k with
    | inl k => rw [dil_left, normal, action_entries]; simp [hr]
    | inr k => rw [dil_right, normal, action_entries, adjoint_comp]; simp [hl]
  rw [DiagData.mixed, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [hz, mul_zero]

theorem low_linear (u : Plus Y q) (ha : 0 < a) (hx : action X = a • Y)
    (hd : diagonalizes A X A.d) (Z : Mat n) :
    A.linear a (dil (normal u.U u.V Z)) = 0 := by
  let E := dil (normal u.U u.V Z)
  have ht : (A.mixed A E)ᵀ = A.mixed A E := by
    unfold E DiagData.mixed
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      dil_transpose, Matrix.mul_assoc]
  apply A.mixed_injective
  ext i j
  rw [A.mixed_linear, show A.mixed A 0 = 0 by simp [DiagData.mixed], Matrix.zero_apply]
  rcases lt_or_ge (a/4) |A.d j| with hj | hj
  · rw [low_mixed u ha hx hd Z hj, mul_zero]
  rcases lt_or_ge (a/4) |A.d i| with hi | hi
  · have he : A.mixed A E i j = A.mixed A E j i := by
      exact congrArg (fun K : Full n => K j i) ht
    change _ * A.mixed A E i j = _
    rw [he, show A.mixed A E j i = 0 from low_mixed u ha hx hd Z hi j, mul_zero]
  have hb {x : ℝ} (h : |x| ≤ a/4) : |x/a| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    linarith only [h, ha]
  rw [kernel, secant_low (hb hi) (hb hj), zero_mul]


def slice (A : DiagData (Idx n)) (f : Fin n → Idx n) (j : Idx n) : Row n :=
  WithLp.toLp 2 fun i => A.U (f i) j

theorem reconstruction (A : DiagData (Idx n)) {f : Fin n → Idx n}
    (hf : Function.Injective f) (x : Row n) :
    ∑ j, ⟪slice A f j, x⟫ • slice A f j = x := by
  ext i
  change EuclideanSpace.proj i (∑ j, ⟪slice A f j, x⟫ • slice A f j) = x i
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, x k * (A.U * A.Uᵀ) (f k) (f i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = x i := by simp [A.full, Matrix.one_apply, hf.eq_iff]

theorem parseval (A : DiagData (Idx n)) {f : Fin n → Idx n}
    (hf : Function.Injective f) (x : Row n) :
    ∑ j, ⟪slice A f j, x⟫ ^ 2 = ‖x‖^2 := by
  have h := congrArg (fun z => ⟪z, x⟫) (reconstruction A hf x)
  simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, sq] using h

theorem response_range (u : Plus Y q) (ha : 0 < a) (hx : action X = a • Y)
    (hd : diagonalizes A X A.d) (hf : diagonalizes A Z (Gevrey.response a ∘ A.d)) :
    (off u.U).comp (action Z) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← reconstruction A Sum.inr_injective x, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, comp_apply, show slice A Sum.inr j = secondPart A j from rfl,
    (directions hf j).1, map_smul, Function.comp_apply]
  rcases lt_or_ge (a/4) |A.d j| with hj | hj
  · rw [(high u ha hx hd hj).1, smul_zero, smul_zero]
  · have hl : |A.d j / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith only [hj, ha]
    rw [Gevrey.response, f_zero hl, mul_zero, zero_smul, smul_zero]

theorem op_bound {e : Idx n → ℝ} (h : diagonalizes A X e)
    (hc : 0 ≤ C) (he : ∀ j, |e j| ≤ C) : op X ≤ C := by
  apply opNorm_le_bound _ hc
  intro x
  let z := action X x
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  have hp₁ : ∑ j, ⟪secondPart A j,x⟫^2 = ‖x‖^2 := parseval A Sum.inr_injective x
  have hp₂ : ∑ j, ⟪firstPart A j,z⟫^2 = ‖z‖^2 := parseval A Sum.inl_injective z
  let u := fun j => ⟪secondPart A j,x⟫
  let v := fun j => e j * ⟪firstPart A j,z⟫
  have hnorm : ‖z‖^2 = ∑ j, u j * v j := by
    calc
      _ = ⟪action X x,z⟫ := (real_inner_self_eq_norm_sq z).symm
      _ = ⟪action X (∑ j, ⟪secondPart A j,x⟫ • secondPart A j),z⟫ := by
        exact congrArg (fun w => ⟪action X w,z⟫) (reconstruction A Sum.inr_injective x).symm
      _ = _ := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, real_inner_smul_left, (directions h j).1, real_inner_smul_left]
  have hv : ∑ j, v j ^ 2 ≤ C^2 * ‖z‖^2 := by
    rw [← hp₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [v, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_abs _).ge.trans
      (pow_le_pow_left₀ (abs_nonneg _) (he j) 2)) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hp).mp
  change ‖z‖ * ‖z‖ ≤ C * ‖x‖ * ‖z‖
  rw [← sq, hnorm]
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans
  change ∑ j, u j ^ 2 = ‖x‖^2 at hp₁
  rw [hp₁]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring)

theorem cutoff_bound (ha : 0 < a) (hd : diagonalizes A X A.d)
    (hf : diagonalizes A Z (Gevrey.response a ∘ A.d)) :
    op (Z-X) ≤ 2*a := by
  have hf' : diagonalizes A (Z-X) ((Gevrey.response a ∘ A.d)-A.d) := by
    rw [diagonalizes, dil_sub, hf, hd, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rfl
  apply op_bound hf' (by positivity)
  intro j
  have hz : Gevrey.response a (A.d j) - A.d j = a * g (A.d j/a) := by
    rw [Gevrey.response, g, mul_sub, mul_div_cancel₀ _ ha.ne']
  rw [Pi.sub_apply, Function.comp_apply, hz, abs_mul, abs_of_pos ha, mul_comm 2,
    ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (g_norm _) ha.le

end Fast.Comparison.Spectral
