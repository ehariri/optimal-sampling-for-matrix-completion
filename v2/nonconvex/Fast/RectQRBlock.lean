import Fast.RectQRSupport

/-!
# Coordinate injections for rectangular blocks

An arbitrary injection is an isometry. Its adjoint restricts to the
specified coordinates, with the original ordering.
-/

open scoped RealInnerProductSpace InnerProduct Classical
open ContinuousLinearMap Fast.Recovery Fast.Numerics
noncomputable section
namespace Fast.Rect

variable {N m n q : ℕ} (u : Fin m ↪ Fin N)

def embed (u : Fin m ↪ Fin N) : Block N m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (Function.extend u (fun i => z i) 0)
    map_add' := by
      intro x y
      ext i
      by_cases hi : i ∈ Set.range u
      · obtain ⟨k,rfl⟩ := hi
        simp only [PiLp.toLp_apply, PiLp.add_apply, u.injective.extend_apply]
      · simp only [PiLp.toLp_apply, PiLp.add_apply, Function.extend_apply' _ _ _ hi,
          Pi.zero_apply, add_zero]
    map_smul' := by
      intro a x
      ext i
      by_cases hi : i ∈ Set.range u
      · obtain ⟨k,rfl⟩ := hi
        simp only [PiLp.toLp_apply, PiLp.smul_apply, u.injective.extend_apply, RingHom.id_apply]
      · simp only [PiLp.toLp_apply, PiLp.smul_apply, Function.extend_apply' _ _ _ hi,
          Pi.zero_apply, smul_zero] }

@[simp] theorem embed_apply (x : Row m) (i : Fin m) : embed u x (u i) = x i :=
  u.injective.extend_apply (fun i => x i) 0 i

theorem embed_outside (x : Row m) {i : Fin N} (hi : i ∉ Set.range u) :
    embed u x i = 0 :=
  by
    change Function.extend _ _ _ i = _
    rw [Function.extend_apply' _ _ _ hi]
    rfl

theorem embed_rows : RectQR.Rows u (embed u) := fun x _ hi => embed_outside u x hi

theorem embed_single (i : Fin m) :
    embed u (EuclideanSpace.single i 1) = EuclideanSpace.single (u i) 1 := by
  ext j
  by_cases hj : j ∈ Set.range u
  · obtain ⟨k,rfl⟩ := hj
    simp [embed_apply, EuclideanSpace.single_apply]
  · have he : j ≠ u i := fun h => hj ⟨i,h.symm⟩
    rw [embed_outside u _ hj]
    simp [EuclideanSpace.single_apply, he]

@[simp] theorem embed_adjoint (x : Row N) (i : Fin m) :
    ((embed u)†) x i = x (u i) := by
  have he := adjoint_inner_left (embed u) (EuclideanSpace.single i 1) x
  simpa only [embed_single, EuclideanSpace.inner_single_right, conj_trivial, one_mul] using he

theorem embed_ortho : Ortho (embed u) := by
  intro x
  have he : ((embed u)†) (embed u x) = x := by ext i; rw [embed_adjoint, embed_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, he, real_inner_self_eq_norm_sq]

theorem reconstruct_rows {A : Block N q} (ha : RectQR.Rows u A) :
    (embed u).comp (((embed u)†).comp A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [comp_apply, comp_apply]
  by_cases hi : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := hi
    rw [embed_apply,embed_adjoint]
  · rw [embed_outside u _ hi, ha x i hi]

theorem rows_iff {A : Block N q} :
    RectQR.Rows u A ↔ (off (embed u)).comp A = 0 := by
  rw [split, sub_eq_zero]
  constructor
  · exact fun ha => (reconstruct_rows u ha).symm
  · intro h
    rw [h]
    exact (embed_rows u).comp _

end Fast.Rect
