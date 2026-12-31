import Fast.RectBase
import Fast.RectQRBlock

/-!
# Rectangular actions and the physical entries of a product

Only matrix entries in the image of the physical pair of coordinate
sets contribute. The induced operator norm is preserved exactly.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics
noncomputable section
namespace Fast.Rect

variable {N m n q : ℕ} (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N)

def rectAction (X : ArrayM m n) : Block m n :=
  Isometry.frame (Matrix.of fun i j => X (i,j))

theorem rectAction_apply (X : ArrayM m n) (z : Row n) (i : Fin m) :
    rectAction X z i = ∑ j, X (i,j) * z j := rfl

theorem action_apply (X : Mat N) (z : Row N) (i : Fin N) :
    action X z i = ∑ j, X (i,j) * z j := by
  rw [← Isometry.vector_matrix X, action_frame]
  rfl

theorem action_pad (X : ArrayM m n) :
    action (pad u v X) = (embed u).comp ((rectAction X).comp ((embed v)†)) := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  rw [action_apply, comp_apply, comp_apply]
  by_cases hi : i ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hi
    rw [embed_apply, rectAction_apply, sum_extend v]
    · simp only [pad_entry, embed_adjoint]
    · intro j hj
      have he : (u i,j) ∉ Set.range (pair u v) := by
        rintro ⟨⟨k,l⟩,h⟩
        exact hj ⟨l,congrArg Prod.snd h⟩
      rw [pad_outside u v X he, zero_mul]
  · rw [embed_outside u _ hi]
    apply Finset.sum_eq_zero
    intro j _
    have he : (i,j) ∉ Set.range (pair u v) := by
      rintro ⟨⟨k,l⟩,h⟩
      exact hi ⟨k,congrArg Prod.fst h⟩
    rw [pad_outside u v X he, zero_mul]

theorem compressed_pad (X : ArrayM m n) :
    ((embed u)†).comp ((action (pad u v X)).comp (embed v)) = rectAction X := by
  rw [action_pad, comp_assoc, comp_assoc, (embed_ortho v).gram, comp_id,
    ← comp_assoc, (embed_ortho u).gram, id_comp]

@[simp] theorem op_pad (X : ArrayM m n) : op (pad u v X) = ‖rectAction X‖ := by
  unfold op
  apply le_antisymm
  · rw [action_pad]
    exact (left_bound (embed_ortho u).norm _).trans (right_bound (embed_ortho v).dual _)
  · rw [← compressed_pad u v X]
    exact (left_bound (embed_ortho u).dual _).trans (right_bound (embed_ortho v).norm _)

theorem restricted_entries (X : Mat N) :
    rectAction (cut u v X) = ((embed u)†).comp ((action X).comp (embed v)) := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  rw [rectAction_apply, comp_apply, comp_apply, embed_adjoint, action_apply, sum_extend v
    (fun j => X (u i,j) * embed v z j)]
  · simp only [embed_apply]
    rfl
  · exact fun j hj => by rw [embed_outside v z hj, mul_zero]

end Fast.Rect
