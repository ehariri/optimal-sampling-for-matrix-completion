import Fast.Isometry.Bridge

/-!
# True and approximate singular frames in the recovery theorem

The compact SVD supplies the reference maps. On the column side the
reference frame is U, and on the row side it is V. Every coefficient
map D into their domain gives a tangent approximant, with the same
coordinate bound relative to its output norm, regardless of the
singular values or the width of the approximate frame.
-/

open MatrixCompletion Fast.Transport
open scoped Matrix

noncomputable section
namespace Fast.Isometry

variable {n r q : ℕ} {M : Mat n n} {μ p δ m η : ℝ}
variable {b : Recovery.Entry n ≃ Recovery.Entry n} {w : Recovery.Entry n → ℝ}
variable {T : Submodule ℝ (Recovery.Mat n)}

/-- The linear map defined by a rectangular matrix with the Euclidean norms. -/
def frame (A : Mat n r) : Recovery.Row r →L[ℝ] Recovery.Row n :=
  A.toEuclideanLin.toContinuousLinearMap

theorem frame_isometry (A : Mat n r) (ha : A.transpose * A = 1) (z : Recovery.Row r) :
    ‖frame A z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  let x := WithLp.ofLp z
  change dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x x
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ha,
    Matrix.one_mulVec]

theorem frame_incoherent (A : Mat n r) (ha : A.transpose * A = 1)
    (lev : ∀ i, (∑ k, A i k ^ 2) ≤ μ * r / n) (z : Recovery.Row r) (i : Fin n) :
    |frame A z i| ≤ Real.sqrt (μ * r / n) * ‖frame A z‖ := by
  rw [frame_isometry A ha]
  apply le_of_sq_le_sq _ (by positivity)
  have h := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (lev i)
  rw [sq_abs, mul_pow, Real.sq_sqrt h, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => z j)).trans
    (mul_le_mul_of_nonneg_right (lev i) (by positivity))

private def colMatrix (c : Fin n → Recovery.Row r) : Mat r n :=
  fun i j => c j i

private def rowMatrix (c : Fin n → Recovery.Row r) : Mat n r :=
  fun i j => c i j

theorem synth_cols (A : Mat n r) (c : Fin n → Recovery.Row r) :
    matrix n (synth (Recovery.cols n) (frame A) c) = A * colMatrix c := rfl

theorem synth_rows (A : Mat n r) (c : Fin n → Recovery.Row r) :
    matrix n (synth (Recovery.rows n) (frame A) c) = rowMatrix c * A.transpose := by
  ext i j
  change (∑ k, A j k * c i k) = ∑ k, c i k * A j k
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cols_tangent (S : CompactSVD M r) (c : Fin n → Recovery.Row r) :
    synth (Recovery.cols n) (frame S.U) c ∈ tangent S := by
  rw [mem_tangent, synth_cols]
  have h : S.U * S.U.transpose * (S.U * colMatrix c) = S.U * colMatrix c := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.U.transpose, S.orthU, Matrix.one_mul]
  simp only [tangentProj, h, add_sub_cancel_right]

theorem rows_tangent (S : CompactSVD M r) (c : Fin n → Recovery.Row r) :
    synth (Recovery.rows n) (frame S.V) c ∈ tangent S := by
  rw [mem_tangent, synth_rows]
  have h : rowMatrix c * S.V.transpose * (S.V * S.V.transpose) =
      rowMatrix c * S.V.transpose := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.V.transpose, S.orthV, Matrix.one_mul]
  simp only [tangentProj, Matrix.mul_assoc (S.U * S.U.transpose), h, add_sub_cancel_left]

/-- This is precisely the two-frame tangent used in the paper. -/
theorem tangent_iff (S : CompactSVD M r) (X : Recovery.Mat n) :
    X ∈ tangent S ↔ ∃ c d : Fin n → Recovery.Row r,
      X = synth (Recovery.cols n) (frame S.U) c + synth (Recovery.rows n) (frame S.V) d := by
  constructor
  · intro hx
    let A := matrix n X
    let C := S.U.transpose * A
    let D := (A - S.U * S.U.transpose * A) * S.V
    let c : Fin n → Recovery.Row r := fun i => WithLp.toLp 2 fun k => C k i
    let d : Fin n → Recovery.Row r := fun i => WithLp.toLp 2 fun k => D i k
    refine ⟨c, d, ?_⟩
    apply (Function.LeftInverse.injective (f := matrix n) (g := vector) vector_matrix)
    rw [map_add, synth_cols, synth_rows]
    change A = S.U * C + D * S.V.transpose
    have h : tangentProj S A = A := (mem_tangent S X).mp hx
    refine h.symm.trans ?_
    simp only [tangentProj, C, D, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  · rintro ⟨c, d, rfl⟩
    exact (tangent S).add_mem (cols_tangent S c) (rows_tangent S d)

/-- Geometry of either true singular frame. -/
structure Reference (b : Recovery.Entry n ≃ Recovery.Entry n)
    (T : Submodule ℝ (Recovery.Mat n)) (m : ℝ)
    (W : Recovery.Row r →L[ℝ] Recovery.Row n) : Prop where
  iso : ∀ z, ‖W z‖ = ‖z‖
  synth_mem : ∀ c, synth b W c ∈ T
  incoherent : ∀ z i, |W z i| ≤ m * ‖W z‖

theorem left_reference (S : CompactSVD M r) (inc : Incoherent S μ) :
    Reference (Recovery.cols n) (tangent S) (Real.sqrt (μ * r / n)) (frame S.U) :=
  ⟨frame_isometry _ S.orthU, cols_tangent S, frame_incoherent _ S.orthU inc.1⟩

theorem right_reference (S : CompactSVD M r) (inc : Incoherent S μ) :
    Reference (Recovery.rows n) (tangent S) (Real.sqrt (μ * r / n)) (frame S.V) :=
  ⟨frame_isometry _ S.orthV, rows_tangent S, frame_incoherent _ S.orthV inc.2⟩

namespace Reference
variable {W : Recovery.Row r →L[ℝ] Recovery.Row n}

theorem sampled (h : Reference b T m W) (hr : RIP (weight w) T δ)
    (hd : 0 ≤ δ) (i : Fin n) :
    ‖(weight (fun j => w (b (i,j)))).comp W‖ ≤ 1 + δ / 2 :=
  true_frame_test hr hd h.iso h.synth_mem i

/-- The approximant is allowed to depend on the mask. It can mix
any singular directions, and D need not be an isometry. -/
theorem approx_synth_mem (h : Reference b T m W)
    (D : Recovery.Row q →L[ℝ] Recovery.Row r) (c : Fin n → Recovery.Row q) :
    synth b (W.comp D) c ∈ T :=
  h.synth_mem (fun i => D (c i))

theorem approx_incoherent (h : Reference b T m W)
    (D : Recovery.Row q →L[ℝ] Recovery.Row r) (z : Recovery.Row q) (i : Fin n) :
    |(W.comp D) z i| ≤ m * ‖(W.comp D) z‖ :=
  h.incoherent (D z) i

/-- The three error tests from the smooth continuation proof suffice
for the full frame record used by recovery. Tangency and incoherence
of the approximant are derived from the compact SVD. -/
def ofApprox (h : Reference b T m W)
    (L : Recovery.Row q →L[ℝ] Recovery.Row n) (D : Recovery.Row q →L[ℝ] Recovery.Row r)
    (hq : q ≤ r) (hL : ∀ z, ‖L z‖ = ‖z‖) (ho : ‖L - W.comp D‖ ≤ η)
    (hs : ∀ i, ‖(weight (fun j => w (b (i,j)))).comp (L - W.comp D)‖ ≤ η)
    (hc : ∀ z i, |(L - W.comp D) z i| ≤ η * m * ‖z‖) :
    Recovery.Frame b w T r η m where
  q := q
  width := hq
  L := L
  L₀ := W.comp D
  iso := hL
  tangent := h.approx_synth_mem D
  ordinary := ho
  weighted := hs
  incoherent := h.approx_incoherent D
  coordinate := hc

/-- The true frame itself gives an admissible supporting space at
zero discrepancy, independently of the mask. -/
def exactFrame (h : Reference b T m W) (w : Recovery.Entry n → ℝ) :
    Recovery.Frame b w T r 0 m where
  q := r
  width := le_rfl
  L := W
  L₀ := W
  iso := h.iso
  tangent := h.synth_mem
  ordinary := by simp
  weighted := by simp
  incoherent := h.incoherent
  coordinate := by simp

end Reference

/-- The true target is supported by both exact frames on every mask. -/
theorem target_supported (S : CompactSVD M r) (inc : Incoherent S μ)
    (w : Recovery.Entry n → ℝ) :
    Recovery.Supported (Recovery.cols n) w (tangent S) r 0 (Real.sqrt (μ*r/n)) (vector M) ∧
    Recovery.Supported (Recovery.rows n) w (tangent S) r 0 (Real.sqrt (μ*r/n)) (vector M) := by
  have inj := Function.LeftInverse.injective (f := matrix n) (g := vector) vector_matrix
  constructor
  · let c : Fin n → Recovery.Row r := fun j =>
      WithLp.toLp 2 (fun k => (Matrix.diagonal S.σ * S.V.transpose) k j)
    refine ⟨(left_reference S inc).exactFrame w, c, inj ?_⟩
    change M = matrix n (synth (Recovery.cols n) (frame S.U) c)
    rw [synth_cols]
    exact S.reconstruct.trans (Matrix.mul_assoc _ _ _)
  · let c : Fin n → Recovery.Row r := fun i =>
      WithLp.toLp 2 (fun k => (S.U * Matrix.diagonal S.σ) i k)
    refine ⟨(right_reference S inc).exactFrame w, c, inj ?_⟩
    change M = matrix n (synth (Recovery.rows n) (frame S.V) c)
    rw [synth_rows]
    exact S.reconstruct

end Fast.Isometry
