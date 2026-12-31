import Fast.NumericsGap
import Fast.Isometry.Dilation
import Fast.WindowsTime
import Fast.GaussianAdaptive

/-!
# Which dyadic steps need a fresh Gaussian test?

The compact SVD of the fixed target and the data-dependent initial scale
produce the finite list of occupied stages. Outside this list the estimate
from the preceding step supplies a deterministic start, regardless of the
size or conditioning of the active singular values.
-/

open scoped RealInnerProductSpace InnerProduct Matrix
open ContinuousLinearMap Fast.Recovery Fast.Isometry
noncomputable section
namespace Fast.Numerics

variable {n q r c l k : ℕ} {Y Z P X : Sq n} {a : ℝ}
    {M : MatrixCompletion.Mat n n}

theorem action_frame (A : MatrixCompletion.Mat n n) :
    action (vector A) = Isometry.frame A := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change ⟪row (vector A) i, z⟫ = (A *ᵥ WithLp.ofLp z) i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

theorem transpose_frame (A : MatrixCompletion.Mat n r) :
    Isometry.frame A.transpose = (Isometry.frame A)† := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change WithLp.ofLp x ⬝ᵥ (A.transpose *ᵥ WithLp.ofLp z) =
    (A *ᵥ WithLp.ofLp x) ⬝ᵥ WithLp.ofLp z
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

theorem diagonal_frame (d : Fin r → ℝ) (x : Row r) (i : Fin r) :
    Isometry.frame (Matrix.diagonal d) x i = d i * x i :=
  Matrix.mulVec_diagonal d (WithLp.ofLp x) i

theorem target_svd (S : MatrixCompletion.CompactSVD M r) (z : Row n) :
    action (vector M) z = Isometry.frame S.U (Isometry.frame (Matrix.diagonal S.σ)
      (((Isometry.frame S.V)†) z)) := by
  rw [action_frame, ← transpose_frame, frame_mul, frame_mul,
    ← S.reconstruct]

/-- Selection of an arbitrary subset of coordinates, including the empty set. -/
def chooseRows (t : Finset (Fin r)) : Block t.card r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => z (t.orderEmbOfFin rfl i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem chooseRows_apply (t : Finset (Fin r)) (z : Row r) (i : Fin t.card) :
    chooseRows t z i = z (t.orderEmbOfFin rfl i) := rfl

theorem chooseRows_selected (t : Finset (Fin r)) (z : Row t.card) (i : Fin t.card) :
    (((chooseRows t)†) z) (t.orderEmbOfFin rfl i) = z i := by
  have he : chooseRows t (EuclideanSpace.single (t.orderEmbOfFin rfl i) 1) =
      EuclideanSpace.single i 1 := by
    ext j
    simp [chooseRows_apply, EuclideanSpace.single_apply]
  have h := adjoint_inner_left (chooseRows t) (EuclideanSpace.single
    (t.orderEmbOfFin rfl i) 1) z
  simpa only [he, EuclideanSpace.inner_single_right, conj_trivial, one_mul] using h

theorem chooseRows_outside (t : Finset (Fin r)) (z : Row t.card) {i : Fin r} (hi : i ∉ t) :
    (((chooseRows t)†) z) i = 0 := by
  have he : chooseRows t (EuclideanSpace.single i 1) = 0 := by
    ext j
    have hne : t.orderEmbOfFin rfl j ≠ i :=
      fun h => hi (h ▸ t.orderEmbOfFin_mem rfl j)
    simp [chooseRows_apply, EuclideanSpace.single_apply, hne]
  have h := adjoint_inner_left (chooseRows t) (EuclideanSpace.single i 1) z
  simpa only [he, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    inner_zero_right] using h

theorem chooseRows_ortho (t : Finset (Fin r)) : Ortho ((chooseRows t)†) := by
  intro z
  have h : chooseRows t (((chooseRows t)†) z) = z := by
    ext i
    exact chooseRows_selected t z i
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, adjoint_inner_left, h, real_inner_self_eq_norm_sq]

theorem chooseRows_zero {t : Finset (Fin r)} {x : Row r}
    (hx : chooseRows t x = 0) {i : Fin r} (hi : i ∈ t) : x i = 0 := by
  have hi' : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨j, rfl⟩ := hi'
  rw [← chooseRows_apply t x j, hx]
  rfl

theorem target_null (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hz : action (vector M) = a • Z) (x : Row n) (hx : ((Isometry.frame S.V)†) x = 0) :
    Z x = 0 := by
  have he := target_svd S x
  rw [hz, smul_apply, hx, map_zero, map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left ha.ne'

/-- Cut the true singular coordinates at 16. The complementary block
lies below 1/8 whenever this stage is absent from the occupied list. -/
theorem target_gap (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hz : action (vector M) = a • Z)
    (hn : ¬ ∃ i, a/8 ≤ S.σ i ∧ S.σ i ≤ 16*a) :
    ∃ (s : ℕ) (W : Block n s), Ortho W ∧
      (∀ x, 16 * ‖W x‖ ≤ ‖Z (W x)‖) ∧
      (∀ x, (W†) x = 0 → ‖Z x‖ ≤ 1/8 * ‖x‖) := by
  let t := Finset.univ.filter fun i => 16*a < S.σ i
  let V := Isometry.frame S.V
  let W := V.comp ((chooseRows t)†)
  let D := Isometry.frame (Matrix.diagonal S.σ)
  have hv : Ortho V := frame_isometry _ S.orthV
  have hw : Ortho W := by
    intro x
    unfold W
    rw [comp_apply, hv, chooseRows_ortho t]
  have he (x : Row n) : a * ‖Z x‖ = ‖D ((V†) x)‖ := by
    have h := congrArg norm (target_svd S x)
    rw [hz, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha, frame_isometry _ S.orthU] at h
    exact h
  refine ⟨t.card, W, hw, ?_, ?_⟩
  · intro x
    apply le_of_mul_le_mul_left _ ha
    rw [he, show (V†) (W x) = ((chooseRows t)†) x by
      unfold W
      rw [comp_apply, ← comp_apply (V†), hv.gram, id_apply]]
    unfold W
    rw [comp_apply, hv, ← mul_assoc]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold D
    rw [diagonal_frame, norm_mul, ← mul_pow]
    by_cases hi : i ∈ t
    · have hi' := (Finset.mem_filter.mp hi).2
      have hs := S.positive i
      rw [Real.norm_eq_abs (S.σ i), abs_of_pos hs]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [hi']) (norm_nonneg _)
    · rw [chooseRows_outside t x hi, norm_zero, mul_zero, mul_zero]
  · intro x hx
    have hx' : chooseRows t ((V†) x) = 0 := by
      unfold W at hx
      rw [adjoint_comp, adjoint_adjoint, comp_apply] at hx
      exact hx
    apply le_of_mul_le_mul_left _ ha
    rw [he, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (((V†).le_of_opNorm_le hv.dual x).trans_eq (one_mul _)) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold D
    rw [diagonal_frame, norm_mul, ← mul_pow]
    by_cases hi : i ∈ t
    · rw [chooseRows_zero hx' hi, norm_zero, mul_zero, mul_zero]
    · have hi' : S.σ i ≤ 16*a :=
        le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsmall : S.σ i < a/8 := lt_of_not_ge fun h => hn ⟨i,h,hi'⟩
      have hs := S.positive i
      rw [Real.norm_eq_abs (S.σ i), abs_of_pos hs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (norm_nonneg _)) 2

/-- Both starting blocks occur in the same sketch. The choice of which
one to use in the proof is independent of the implementation. -/
structure Sketch (Y X P : Sq n) (c : ℕ) (g : Gaussian.Draw n r) where
  leading : Band Y r
  ordered : ∀ x, ‖leading.rest‖ * ‖x‖ ≤ ‖leading.S x‖
  l : ℕ
  W : Block n l
  iso : Ortho W
  supported : X.comp (off W) = 0
  random : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp (Gaussian.block g)) = 0
  recycled : (outside P).comp ((Power.sketch Y (Y†) (100*c)).comp W) = 0

namespace Sketch
variable {g : Gaussian.Draw n r} (s : Sketch Y X P c g)

theorem start (u : Plus Y q) (S : MatrixCompletion.CompactSVD M r)
    (hn : 2 ≤ n) (hc : n ≤ 2^c) (ha : 0 < a) (hz : action (vector M) = a • Z)
    (he : ‖Y-Z‖ ≤ 1/100) (hx : ‖Y-X‖ ≤ 601/100)
    (hg : (∃ i, a/8 ≤ S.σ i ∧ S.σ i ≤ 16*a) → Gaussian.Good s.leading.V g) :
    Nonempty (u.Start P (1 / (n:ℝ)^60)) := by
  by_cases hm : ∃ i, a/8 ≤ S.σ i ∧ S.σ i ≤ 16*a
  · have hb := Plus.leading_tail s.leading s.ordered (target_null S ha hz) he
    exact (hg hm).start hn hc u s.leading hb (u.inside s.leading (hb.trans_lt (by norm_num)))
      ((left_bound s.leading.right.dual _).trans u.right.norm) s.random
  · obtain ⟨m,V,hv,hh,hl⟩ := target_gap S ha hz hm
    obtain ⟨_,hf,ht⟩ := u.unoccupied hv hh hl he
    exact u.recycled_start (by omega) hc hf ht s.iso s.supported hx s.recycled

theorem start_physical (u : Plus Y q) (S : MatrixCompletion.CompactSVD M r)
    {input old : Mat n} (hn : 2 ≤ n) (hc : n ≤ 2^c) (ha : 0 < a)
    (hi : action input = a • Y) (ho : action old = a • X)
    (he : op (input-vector M) ≤ a/100) (hx : op (old-vector M) ≤ 6*a)
    (hg : (∃ i, a/8 ≤ S.σ i ∧ S.σ i ≤ 16*a) → Gaussian.Good s.leading.V g) :
    Nonempty (u.Start P (1 / (n:ℝ)^60)) := by
  let Z := a⁻¹ • action (vector M)
  have hz : action (vector M) = a • Z := (smul_inv_smul₀ ha.ne' _).symm
  refine s.start u S hn hc ha hz ?_ (recycled_distance ha hi ho he hx) hg
  rw [op, action_sub, hi, hz, ← _root_.smul_sub a Y Z, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha] at he
  apply le_of_mul_le_mul_left _ ha
  linarith only [he]

end Sketch

end Fast.Numerics
