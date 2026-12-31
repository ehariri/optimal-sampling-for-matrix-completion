import Fast.Comparison
import Fast.NumericsFrame

/-!
# The tested subspace is the kernel of a two-sided compression

Identify the normal projection explicitly. Vanishing of the derivative
on the lower-right block and containment of the filtered output in the
large singular space then give the projection identities, without any
hypothesis on the relative positions of the computed and reference spaces.
-/

open Fast.Recovery Fast.Transport Fast.Numerics ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Comparison

variable {n q l r : ℕ} {w : Entry n → ℝ} {T : Submodule ℝ (Mat n)} {η m : ℝ}
    {L : Numerics.Block n q} {R : Numerics.Block n l}

private def whole (n : ℕ) : Block n (Row n) where
  left := .id ℝ (Row n)
  right := .id ℝ (Row n)
  left_norm := opNorm_le_bound _ (by norm_num) fun _ => (one_mul _).symm.le
  right_norm := opNorm_le_bound _ (by norm_num) fun _ => (one_mul _).symm.le

def entries (A : Sq n) : Mat n := (whole n).extract A

@[simp] theorem action_entries (A : Sq n) : action (entries A) = A := by
  rw [entries, Block.extraction]
  exact (id_comp _).trans (comp_id _)

theorem action_injective : Function.Injective (action (n := n)) := by
  intro X Y h
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [h, sub_self, norm_zero, mul_zero] using matrix_norm_bound X Y

@[simp] theorem entries_action (X : Mat n) : entries (action X) = X :=
  action_injective (action_entries _)

private theorem left_frobenius {A : Sq n} (ha : ‖A‖ ≤ 1) (X : Mat n) :
    ‖entries (A.comp (action X))‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sum_fibers (cols n), sum_fibers (cols n) X]
  apply Finset.sum_le_sum
  intro i _
  rw [← action_col, action_entries, comp_apply, action_col]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)) 2

private theorem right_frobenius {A : Sq n} (ha : ‖A‖ ≤ 1) (X : Mat n) :
    ‖entries ((action X).comp A)‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sum_fibers (rows n), sum_fibers (rows n) X]
  apply Finset.sum_le_sum
  intro i _
  rw [← action_row, action_entries, adjoint_comp, comp_apply, action_row]
  exact pow_le_pow_left₀ (norm_nonneg _) (((A†).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((adjoint.norm_map A).le.trans ha))) 2

/-- Compression onto the complements of the left and right frames. -/
def normal (L : Numerics.Block n q) (R : Numerics.Block n l) (X : Mat n) : Mat n :=
  entries ((off L).comp ((action X).comp (off R)))

theorem normal_le (hl : Ortho L) (hr : Ortho R) (X : Mat n) :
    ‖normal L R X‖ ≤ ‖X‖ := by
  have h := (left_frobenius hl.compl _).trans (right_frobenius hr.compl X)
  rw [action_entries] at h
  exact h

theorem normal_remainder (hl : Ortho L) (hr : Ortho R) (X : Mat n) :
    normal L R (X - normal L R X) = 0 := by
  apply action_injective
  have hzero : action (0 : Mat n) = 0 := by
    simpa using action_sub (0 : Mat n) 0
  rw [hzero, normal, normal, action_sub, action_entries, action_entries,
    sub_comp, comp_sub, comp_assoc (off L) _ (off R), ← comp_assoc (off L) (off L),
    off_idem hl, comp_assoc (action X), off_idem hr, sub_self]

/-- A contractive idempotent on Frobenius space is the orthogonal
projection complementary to its kernel. The kernel may have any rank. -/
theorem normal_eq (hl : Ortho L) (hr : Ortho R)
    {V : Submodule ℝ (Mat n)} (hv : ∀ z, z ∈ V ↔ normal L R z = 0)
    (z : Mat n) : z - V.starProjection z = normal L R (z - V.starProjection z) := by
  let x := z - V.starProjection z
  let y := x - normal L R x
  have hy : y ∈ V := (hv _).mpr (normal_remainder hl hr x)
  have ho : ⟪x, y⟫ = 0 := Submodule.starProjection_inner_eq_zero z y hy
  have hn : ‖x-y‖ ≤ ‖x‖ := by
    rw [show x-y = normal L R x by unfold y; abel]
    exact normal_le hl hr x
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_sub_sq_real, ho] at hs
  have hh : ‖y‖ ≤ 0 := by nlinarith only [hs]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

/-- Zero lower-right block yields a difference of two supported
matrices, even with different frame widths. -/
theorem normal_support (a : Approx (cols n) w T r η m L)
    (b : Approx (rows n) w T r η m R) {z : Mat n} (hz : normal L R z = 0) :
    ∃ X Y, z = X - Y ∧ Supported (rows n) w T r η m X ∧
      Supported (cols n) w T r η m Y := by
  let X := entries ((action z).comp (onto R))
  let Y := X - z
  have hX : action X = (action z).comp (onto R) := action_entries _
  have hz₀ : (off L).comp ((action z).comp (off R)) = 0 := by
    rw [← action_entries ((off L).comp _)]
    change action (normal L R z) = 0
    rw [hz]
    simpa using action_sub (0 : Mat n) 0
  have hY : (off L).comp (action Y) = 0 := by
    have he : action Y = -((action z).comp (off R)) := by
      rw [show Y = X-z by rfl, action_sub, hX, off, comp_sub, comp_id, neg_sub]
    rw [he, comp_neg, hz₀, neg_zero]
  refine ⟨X, Y, by unfold Y; abel, ?_, ?_⟩
  · refine row_support b.frame (H := (R†).comp ((action z)†)) ?_
    rw [hX, adjoint_comp, onto_adjoint, onto, comp_assoc]
    rfl
  · rw [Numerics.split] at hY
    exact column_support a.frame (H := (L†).comp (action Y)) (sub_eq_zero.mp hY)

theorem output_support (a : Approx (cols n) w T r η m L)
    {X : Mat n} (hz : (off L).comp (action X) = 0) :
    Supported (cols n) w T r η m X := by
  rw [Numerics.split] at hz
  exact column_support a.frame (H := (L†).comp (action X)) (sub_eq_zero.mp hz)

end Fast.Comparison
