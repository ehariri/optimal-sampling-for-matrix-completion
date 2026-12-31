import Fast.RectBase
import Fast.Isometry.Frames

/-!
# Padding a rectangular compact SVD
Both frame embeddings extend by zero. They do not change the nonzero
singular values. The common leverage radius suffices for the input
to the square theorem. Output leverage will use the individual rows.
-/
noncomputable section
namespace Fast.Rect
open Finset Recovery Isometry
open MatrixCompletion (CompactSVD Incoherent)

variable {a b n r : ℕ} (u : Fin a ↪ Fin n) (v : Fin b ↪ Fin n)
    {M : MatrixCompletion.Mat a b} {μ : ℝ}

def extend (A : MatrixCompletion.Mat a r) : MatrixCompletion.Mat n r :=
  Matrix.of (Function.extend u (fun i => A i) 0)

@[simp] theorem extend_on (A : MatrixCompletion.Mat a r) (i : Fin a) :
    extend u A (u i) = A i :=
  u.injective.extend_apply _ _ _

theorem extend_off (A : MatrixCompletion.Mat a r) {i : Fin n} (hi : i ∉ Set.range u) :
    extend u A i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem orth (A : MatrixCompletion.Mat a r) (ha : A.transpose * A = 1) :
    (extend u A).transpose * extend u A = 1 := by
  rw [← ha]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_extend u _ (by intro k hk; simp [extend_off u A hk])]
  simp

def ambient (M : MatrixCompletion.Mat a b) : MatrixCompletion.Mat n n :=
  matrix n (pad u v (vec M))

@[simp] theorem vector_ambient (M : MatrixCompletion.Mat a b) :
    vector (ambient u v M) = pad u v (vec M) := rfl

theorem not_left {i j : Fin n} (hi : i ∉ Set.range u) :
    (i,j) ∉ Set.range (pair u v) := by
  rintro ⟨⟨x,y⟩,h⟩
  exact hi ⟨x,congrArg Prod.fst h⟩

theorem not_right {i j : Fin n} (hj : j ∉ Set.range v) :
    (i,j) ∉ Set.range (pair u v) := by
  rintro ⟨⟨x,y⟩,h⟩
  exact hj ⟨y,congrArg Prod.snd h⟩

def padded (S : CompactSVD M r) : CompactSVD (ambient u v M) r where
  U := extend u S.U
  V := extend v S.V
  σ := S.σ
  positive := S.positive
  orthU := orth u _ S.orthU
  orthV := orth v _ S.orthV
  reconstruct := by
    ext i j
    change pad u v (vec M) (i,j) = _
    by_cases hi : i ∈ Set.range u
    · obtain ⟨x,rfl⟩ := hi
      by_cases hj : j ∈ Set.range v
      · obtain ⟨y,rfl⟩ := hj
        rw [pad_entry]
        have h := congrArg (fun A : MatrixCompletion.Mat a b => A x y) S.reconstruct
        simpa [vec, Matrix.mul_apply] using h
      · rw [pad_outside u v _ (not_right u v hj)]
        simp [Matrix.mul_apply, extend_off v S.V hj]
    · rw [pad_outside u v _ (not_left u v hi)]
      simp [Matrix.mul_apply, extend_off u S.U hi]

def lifted (a b n : ℕ) (μ : ℝ) := μ * n / (min a b:ℕ)

theorem lifted_ge (ha : 0 < a) (hb : 0 < b) (han : a ≤ n) (hμ : 1 ≤ μ) :
    1 ≤ lifted a b n μ := by
  have h₁ : (0:ℝ) < (min a b:ℕ) := by exact_mod_cast lt_min ha hb
  rw [lifted,le_div_iff₀ h₁,one_mul]
  exact le_trans (Nat.cast_le.mpr ((min_le_left a b).trans han))
    (le_mul_of_one_le_left (by positivity) hμ)

theorem lift_eq (hn : 0 < n) :
    lifted a b n μ * r / n = μ*r/(min a b:ℕ) := by
  unfold lifted
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem extend_bound (A : MatrixCompletion.Mat a r) {s : ℕ}
    (hs : 0 < s) (hs' : s ≤ a) (hμ : 1 ≤ μ)
    (hA : ∀ i, (∑ k, A i k ^ 2) ≤ μ*r/a) :
    ∀ i, (∑ k, extend u A i k ^ 2) ≤ μ*r/s := by
  intro i
  by_cases hi : i ∈ Set.range u
  · obtain ⟨j,rfl⟩ := hi
    rw [extend_on]
    exact le_trans (hA j) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast hs'))
  · simp only [extend_off u A hi, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero]
    positivity

theorem padded_inc (S : CompactSVD M r) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hμ : 1 ≤ μ) (inc : Incoherent S μ) :
    Incoherent (padded u v S) (lifted a b n μ) := by
  unfold Incoherent
  rw [lift_eq hn]
  exact ⟨extend_bound u _ (lt_min ha hb) (min_le_left _ _) hμ inc.1,
    extend_bound v _ (lt_min ha hb) (min_le_right _ _) hμ inc.2⟩

theorem frame_rank (A : MatrixCompletion.Mat a r) (h : A.transpose * A = 1) : r ≤ a := by
  have hi : Function.Injective (frame A).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact norm_eq_zero.mp ((frame_isometry _ h x).symm.trans
      (by change ‖(frame A).toLinearMap x‖ = 0; rw [hx,norm_zero]))
  simpa [Row,Transport.Vec] using (LinearMap.finrank_le_finrank_of_injective hi)

end Fast.Rect
