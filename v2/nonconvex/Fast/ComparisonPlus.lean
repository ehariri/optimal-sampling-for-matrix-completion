import Fast.NumericsOccupied
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Existence of the singular blocks used by the comparison

The right frame selects a subset of an orthonormal eigenbasis of Y*Y.
The left frame and the inverse on the retained block are then explicit.
The proof includes empty blocks and keeps all ties at the threshold.
-/

open Fast.Recovery Fast.Transport Fast.Numerics ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Comparison

variable {n q : ℕ} {Y : Sq n} {a : ℝ}

namespace Selection

theorem of_gram {U : Numerics.Block n q}
    (h : (U†).comp U = ContinuousLinearMap.id ℝ (Row q)) : Ortho U := by
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, ← comp_apply, h, id_apply,
    real_inner_self_eq_norm_sq]

theorem symmetric (s : Fin q → ℝ) : (weight s)† = weight s := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem tail {b : OrthonormalBasis (Fin n) ℝ (Row n)}
    {s : Fin n → ℝ} (ha : 0 ≤ a)
    (h : ∀ x i, b.repr (((Y†).comp Y) x) i = s i * b.repr x i)
    (x : Row n) (hx : ∀ i, a^2 ≤ s i → b.repr x i = 0) :
    ‖Y x‖ ≤ a * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, ← comp_apply,
    ← b.repr.inner_map_map, PiLp.inner_apply, mul_pow, ← b.repr.norm_map x,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  rcases le_total (a^2) (s i) with hi | hi
  · rw [hx i hi]; simp
  · linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (b.repr x i))]

end Selection

/-- The selected positive square roots are diagonal in the right
singular frame. The unselected complement is controlled separately. -/
structure Selection (Y : Sq n) (a : ℝ) (q : ℕ) where
  V : Numerics.Block n q
  s : Fin q → ℝ
  iso : Ortho V
  low : ∀ i, a ≤ s i
  relation : ((Y†).comp Y).comp V = V.comp ((weight s).comp (weight s))
  rest : ∀ x, (V†) x = 0 → ‖Y x‖ ≤ a * ‖x‖

namespace Selection

theorem exists_of_diagonal {b : OrthonormalBasis (Fin n) ℝ (Row n)}
    {s : Fin n → ℝ} (ha : 0 < a)
    (h : ∀ x i, b.repr (((Y†).comp Y) x) i = s i * b.repr x i) :
    ∃ q, Nonempty (Selection Y a q) := by
  let t := Finset.univ.filter (fun i => a^2 ≤ s i)
  let f := t.orderEmbOfFin rfl
  let v (i : Fin t.card) := Real.sqrt (s (f i))
  let V := (b.repr.symm.toContinuousLinearEquiv : Sq n).comp ((chooseRows t)†)
  have hr : (V†) = (chooseRows t).comp (b.repr.toContinuousLinearEquiv : Sq n) := by
    unfold V
    rw [adjoint_comp, adjoint_adjoint]
    have he : (b.repr.symm.toContinuousLinearEquiv : Sq n)† =
        (b.repr.toContinuousLinearEquiv : Sq n) := b.repr.symm.adjoint_eq_symm
    rw [he]
  have ht (i : Fin t.card) : a^2 ≤ s (f i) :=
    (Finset.mem_filter.mp (t.orderEmbOfFin_mem rfl i)).2
  refine ⟨t.card, ⟨V, v, ?_, fun i => Real.le_sqrt_of_sq_le (ht i), ?_, ?_⟩⟩
  · intro z
    exact (b.repr.symm.norm_map _).trans (chooseRows_ortho t z)
  · have he : (V†).comp ((Y†).comp Y) = ((weight v).comp (weight v)).comp (V†) := by
      rw [hr]
      apply ContinuousLinearMap.ext
      intro z
      ext i
      change b.repr (((Y†).comp Y) z) (f i) = v i * (v i * b.repr z (f i))
      rw [h, ← mul_assoc, ← sq, Real.sq_sqrt ((sq_nonneg _).trans (ht i))]
    have he' := congrArg (fun D : Numerics.Block t.card n => D†) he
    simp only [adjoint_comp, adjoint_adjoint, symmetric] at he'
    exact he'
  · intro x hx
    rw [hr] at hx
    exact tail ha.le h x (fun _ hi => chooseRows_zero (t := t) (x := b.repr x) hx
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))

theorem existence (Y : Sq n) (ha : 0 < a) : ∃ q, Nonempty (Selection Y a q) := by
  let T := ((Y†).comp Y).toLinearMap
  have hs : T.IsSymmetric := by
    intro x y
    change ⟪(Y†) (Y x),y⟫ = ⟪x, (Y†) (Y y)⟫
    rw [adjoint_inner_left, adjoint_inner_right]
  have hn : Module.finrank ℝ (Row n) = n := by simp [Row, Vec]
  apply exists_of_diagonal (b := hs.eigenvectorBasis hn) (s := hs.eigenvalues hn) ha
  intro x i
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hs.eigenvectorBasis_apply_self_apply hn x i


variable (d : Selection Y a q)

def S := weight d.s
def R := weight fun i => (d.s i)⁻¹
def U := Y.comp (d.V.comp d.R)

theorem right_inv (ha : 0 < a) : d.S.comp d.R = ContinuousLinearMap.id ℝ (Row q) := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [S, R, comp_apply, weight_apply, weight_apply, ← mul_assoc,
    mul_inv_cancel₀ (ha.trans_le (d.low i)).ne', one_mul, id_apply]

theorem left_inv (ha : 0 < a) : d.R.comp d.S = ContinuousLinearMap.id ℝ (Row q) := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [S, R, comp_apply, weight_apply, weight_apply, ← mul_assoc,
    inv_mul_cancel₀ (ha.trans_le (d.low i)).ne', one_mul, id_apply]

theorem inverse_bound (ha : 0 < a) : ‖d.R‖ ≤ 1/a := by
  apply weight_bound (by positivity)
  intro i
  have hp := ha.trans_le (d.low i)
  rw [abs_of_pos (by positivity), ← one_div]
  exact one_div_le_one_div_of_le ha (d.low i)

theorem forward (ha : 0 < a) : Y.comp d.V = d.U.comp d.S := by
  rw [U, comp_assoc, comp_assoc, d.left_inv ha, comp_id]

theorem backward (ha : 0 < a) : (Y†).comp d.U = d.V.comp d.S := by
  have he : ((Y†).comp Y).comp d.V = d.V.comp (d.S.comp d.S) := d.relation
  rw [U, ← comp_assoc, ← comp_assoc, he, comp_assoc, comp_assoc, d.right_inv ha, comp_id]

theorem left (ha : 0 < a) : Ortho d.U := by
  apply of_gram
  have hs : (d.R†) = d.R := symmetric _
  conv_lhs => lhs; unfold U
  rw [adjoint_comp, adjoint_comp, hs, comp_assoc, d.backward ha, comp_assoc, ← comp_assoc
    (d.V†), d.iso.gram, id_comp, d.left_inv ha]

def band (ha : 0 < a) : Band Y q where
  U := d.U
  V := d.V
  S := d.S
  left := d.left ha
  right := d.iso
  symmetric := symmetric _
  forward := d.forward ha
  backward := d.backward ha

theorem bound (ha : 0 < a) : ‖(d.band ha).rest‖ ≤ a := by
  rw [← Band.right_low]
  apply opNorm_le_bound _ ha.le
  intro x
  have he : (d.V†).comp (off d.V) = 0 := by
    rw [off, comp_sub, comp_id, onto, ← comp_assoc (d.V†), d.iso.gram, id_comp, sub_self]
  exact (d.rest (off d.V x) (by rw [← comp_apply, he, zero_apply])).trans
    (mul_le_mul_of_nonneg_left (((off d.V).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) d.iso.compl)) ha.le)

theorem floor (ha : 0 < a) (x : Row q) : a * ‖x‖ ≤ ‖d.S x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [S, weight_apply, norm_mul, Real.norm_eq_abs (d.s i), abs_of_pos (ha.trans_le (d.low i)),
    mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (d.low i) 2) (sq_nonneg _)

end Selection

/-- At every stage one may choose this singular block, independently
of the mask, the comparison sequence, and any assumption on the signal. -/
theorem plus_exists (Y : Sq n) : ∃ q, Nonempty (Plus Y q) := by
  have ha : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨q,⟨d⟩⟩ := Selection.existence Y ha
  exact ⟨q, ⟨⟨d.band ha, d.R, d.right_inv ha, (d.inverse_bound ha).trans_eq (by norm_num), d.bound ha⟩⟩⟩

theorem middle_exists (Y : Sq n) : ∃ q, Nonempty (Middle Y q) := by
  have ha : (0:ℝ) < 3/8 := by norm_num
  obtain ⟨q,⟨d⟩⟩ := Selection.existence Y ha
  exact ⟨q, ⟨⟨d.band ha, d.floor ha, d.bound ha⟩⟩⟩

end Fast.Comparison
