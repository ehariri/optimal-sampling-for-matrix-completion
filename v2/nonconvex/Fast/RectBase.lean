import Fast.RectLawBase
import Fast.Isometry.Bridge

/-!
# Physical and ambient coordinates
The two inclusions are arbitrary. All padding identities are pointwise,
so that they apply to adaptively chosen iterates as well.
-/
noncomputable section
namespace Fast.Rect
open Recovery Finset

abbrev ArrayM (a b : ℕ) := EuclideanSpace ℝ (Fin a × Fin b)

variable {a b n : ℕ} (u : Fin a ↪ Fin n) (v : Fin b ↪ Fin n)

def pair : (Fin a × Fin b) ↪ Entry n := u.prodMap v

@[simp] theorem pair_apply (i : Fin a) (j : Fin b) :
    pair u v (i,j) = (u i,v j) := rfl

def vec (M : MatrixCompletion.Mat a b) : ArrayM a b :=
  WithLp.toLp 2 fun x => M x.1 x.2

def observed (Ω : Finset (Fin a × Fin b)) (X : ArrayM a b) : ArrayM a b :=
  WithLp.toLp 2 fun i => if i ∈ Ω then X i else 0

def pad (X : ArrayM a b) : Mat n :=
  WithLp.toLp 2 (Function.extend (pair u v) (fun i => X i) 0)

def cut (X : Mat n) : ArrayM a b :=
  WithLp.toLp 2 (fun i => X (pair u v i))

@[simp] theorem pad_apply (X : ArrayM a b) (i : Fin a × Fin b) :
    pad u v X (pair u v i) = X i :=
  (pair u v).injective.extend_apply _ _ _

@[simp] theorem pad_entry (X : ArrayM a b) (i : Fin a) (j : Fin b) :
    pad u v X (u i,v j) = X (i,j) := pad_apply u v X (i,j)

theorem pad_outside (X : ArrayM a b) {i : Entry n} (hi : i ∉ Set.range (pair u v)) :
    pad u v X i = 0 := by
  change Function.extend _ _ _ i = _
  rw [Function.extend_apply' _ _ _ hi]
  rfl

@[simp] theorem cut_pad (X : ArrayM a b) : cut u v (pad u v X) = X := by
  ext i
  exact pad_apply u v X i

theorem pad_sub (X Y : ArrayM a b) : pad u v (X - Y) = pad u v X - pad u v Y := by
  ext i
  by_cases hi : i ∈ Set.range (pair u v)
  · obtain ⟨e,rfl⟩ := hi
    simp
  · simp [pad_outside u v _ hi]

theorem observe_pad (Ω : Finset (Entry n)) (X : ArrayM a b) :
    observe Ω (pad u v X) = pad u v (observed (RectLaw.mask (pair u v) Ω) X) := by
  ext i
  by_cases hi : i ∈ Set.range (pair u v)
  · obtain ⟨e,rfl⟩ := hi
    simp [observe,observed,ite_mul]
  · simp [observe,pad_outside u v _ hi]

theorem sum_extend {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (f : J → ℝ) (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  rw [← Finset.sum_map]
  refine (Finset.sum_subset (subset_univ _) ?_).symm
  intro j _ hj
  exact hf _ (by simpa [Set.mem_range] using hj)

@[simp] theorem norm_pad (X : ArrayM a b) : ‖pad u v X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_extend (pair u v) _ (fun j hj => by simp [pad_outside u v _ hj])]
  simp

end Fast.Rect
