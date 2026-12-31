import Fast.Isometry.Basis
import Fast.Recovery

/-!
# From the tangent projector on ordinary matrices to the recovery space

The previous matrix-completion proof uses a pair of matrix indices. The
recovery statement here uses a Euclidean vector indexed by the same pairs.
We identify the two explicitly, so the sampling map in the conclusion
is the actual mask operator used by `Recovery.Run.Event`.
-/

open MatrixCompletion MatrixCompletion.LocalIsometryProof
open Fast.Transport

noncomputable section
namespace Fast.Isometry

variable {n r : ℕ} {M : Mat n n} {p δ : ℝ}

/-- Undo the entry indexing of the recovery vector. -/
def matrix (n : ℕ) : Recovery.Mat n →ₗ[ℝ] Mat n n where
  toFun z := fun i j => z (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Put a square real matrix into the Euclidean recovery space. -/
def vector (M : Mat n n) : Recovery.Mat n :=
  WithLp.toLp 2 fun e => M e.1 e.2

@[simp] theorem matrix_vector (M : Mat n n) : matrix n (vector M) = M := rfl
@[simp] theorem vector_matrix (X : Recovery.Mat n) : vector (matrix n X) = X := rfl

/-- The concrete true tangent is the fixed space of
`Z ↦ UUᵀ Z + Z VVᵀ - UUᵀ Z VVᵀ` in Frobenius coordinates. -/
def tangent (S : CompactSVD M r) : Submodule ℝ (Recovery.Mat n) :=
  (SampleReuse.tangentSpace S).comap (matrix n)

theorem mem_tangent (S : CompactSVD M r) (X : Recovery.Mat n) :
    X ∈ tangent S ↔ tangentProj S (matrix n X) = matrix n X := Iff.rfl

theorem target_mem (S : CompactSVD M r) : vector M ∈ tangent S := by
  rw [mem_tangent, matrix_vector]
  have h : S.U * S.U.transpose * M = M := by
    conv_lhs => enter [2]; rw [S.reconstruct]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S.U, S.orthU, Matrix.mul_one]
    exact S.reconstruct.symm
  simp only [tangentProj, h, add_sub_cancel_right]

theorem target_ne_zero (S : CompactSVD M r) (hr : 1 ≤ r) : vector M ≠ 0 := by
  intro he
  have hz : M = 0 := by simpa using congrArg (matrix n) he
  have hd : S.U.transpose * M * S.V = Matrix.diagonal S.σ := by
    conv_lhs => enter [1,2]; rw [S.reconstruct]
    simp only [Matrix.mul_assoc, S.orthV, Matrix.mul_one, ← Matrix.mul_assoc S.U.transpose,
      S.orthU, Matrix.one_mul]
  let i : Fin r := ⟨0,hr⟩
  have hi := congrArg (fun A : Mat r r => A i i) hd
  simp [hz] at hi
  exact (S.positive i).ne hi

theorem target_rank (S : CompactSVD M r) : Recovery.rank (vector M) ≤ r := by
  let v : Fin r → Recovery.Row n := fun k => WithLp.toLp 2 (fun j => S.V j k)
  have h : Recovery.rowSpace (vector M) ≤ Submodule.span ℝ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : Recovery.row (vector M) i =
        ∑ k, (S.U * Matrix.diagonal S.σ) i k • v k := by
      ext j
      let π : Recovery.Row n →ₗ[ℝ] ℝ :=
        { toFun := fun z => z j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      change M i j = π (∑ k, (S.U * Matrix.diagonal S.σ) i k • v k)
      rw [map_sum]
      change M i j = ∑ k, (S.U * Matrix.diagonal S.σ) i k * S.V j k
      conv_lhs => rw [S.reconstruct]
      rfl
    rw [hi]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))
  exact (Submodule.finrank_mono h).trans
    (by simpa using finrank_range_le_card v)

theorem norm_sq_eq (X : Recovery.Mat n) :
    ‖X‖ ^ 2 = frobeniusInner (matrix n X) (matrix n X) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq, frobeniusInner]
  rfl

theorem sampler_norm_sq {Ω : Sample n n} (hp : 0 < p) (X : Recovery.Mat n) :
    ‖Recovery.sampler Ω p X‖ ^ 2 =
      frobeniusInner (bernoulliSample p Ω (matrix n X)) (matrix n X) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobeniusInner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖(if (i,j) ∈ Ω then 1 / Real.sqrt p else 0) * X (i,j)‖ ^ (2:ℕ) =
    p⁻¹ * (if (i,j) ∈ Ω then X (i,j) else 0) * X (i,j)
  by_cases h : (i,j) ∈ Ω
  · rw [if_pos h, if_pos h, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt hp.le]
    ring
  · simp [h]

/-- On the tangent, the centered sampling error controls the quadratic
RIP with exactly the same deviation parameter. -/
theorem rip_of_centered (S : CompactSVD M r) {Ω : Sample n n} (hp : 0 < p)
    (h : OperatorNormLE (centeredSum S p Ω) δ) :
    RIP (Recovery.sampler Ω p) (tangent S) δ := by
  intro X hx
  have ht := (mem_tangent S X).mp hx
  have bound := tangentError_le_of_centeredSum S hp Ω h (matrix n X)
  rw [ht] at bound
  calc
    |‖Recovery.sampler Ω p X‖ ^ 2 - ‖X‖ ^ 2| =
        |frobeniusInner (tangentError S p Ω (matrix n X)) (matrix n X)| := by
      rw [sampler_norm_sq hp, norm_sq_eq, tangentError,
          show ∀ A B C : Mat n n, frobeniusInner (A-B) C =
              frobeniusInner A C - frobeniusInner B C from fun _ _ _ => by
            simp only [frobeniusInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib],
          tangentProj_selfAdjoint, ht]
    _ ≤ frobeniusNorm (tangentError S p Ω (matrix n X)) * frobeniusNorm (matrix n X) :=
      abs_frobeniusInner_le _ _
    _ ≤ δ * frobeniusNorm (matrix n X) * frobeniusNorm (matrix n X) :=
      mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)
    _ = δ * ‖X‖ ^ 2 := by
      rw [mul_assoc, ← sq, frobeniusNorm_sq, norm_sq_eq]

end Fast.Isometry
