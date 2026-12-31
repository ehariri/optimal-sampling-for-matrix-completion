import Fast.Isometry.Frames

/-!
# The actual doubled singular frames

The frame used for the eigenvector comparison is diag(U,V).
Restriction to either half gives a tangent synthesizer, with the
incoherence inequality in `Numerics.Powers` even before any mixing
of eigenvectors. The restriction uses the same coordinates as the
normalized symmetric dilation of the target matrix.
-/

open MatrixCompletion Fast.Transport
open Fast.Recovery (Row)
open scoped Matrix

noncomputable section
namespace Fast.Isometry

variable {n r q : ℕ} {M : Mat n n} {μ : ℝ}

/-- Identify a pair of copies of the index set with doubled coordinates. -/
def halves (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2*n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

def first (n : ℕ) : Row (2*n) →L[ℝ] Row n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => z (halves n (Sum.inl i))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def second (n : ℕ) : Row (2*n) →L[ℝ] Row n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => z (halves n (Sum.inr i))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def pair (x y : Row n) : Row (2*n) :=
  WithLp.toLp 2 fun i => Sum.elim (fun j => x j) (fun j => y j) ((halves n).symm i)

@[simp] theorem first_pair (x y : Row n) : first n (pair x y) = x := by
  ext i
  change Sum.elim (fun j => x j) (fun j => y j) ((halves n).symm (halves n (Sum.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem second_pair (x y : Row n) : second n (pair x y) = y := by
  ext i
  change Sum.elim (fun j => x j) (fun j => y j) ((halves n).symm (halves n (Sum.inr i))) = y i
  rw [Equiv.symm_apply_apply]
  rfl

theorem halves_ext {x y : Row (2*n)} (h : first n x = first n y) (k : second n x = second n y) :
    x = y := by
  ext i
  obtain ⟨i, rfl⟩ := (halves n).surjective i
  cases i with
  | inl j => exact congrArg (fun z : Row n => z j) h
  | inr j => exact congrArg (fun z : Row n => z j) k

theorem norm_sq_halves (z : Row (2*n)) : ‖z‖^2 = ‖first n z‖^2 + ‖second n z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (halves n).sum_comp (fun k => ‖z k‖^2),
    Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

theorem first_contracts (n : ℕ) : ‖first n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_halves z]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem second_contracts (n : ℕ) : ‖second n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq_halves z]
  exact le_add_of_nonneg_left (sq_nonneg _)

def stack (L R : Row q →L[ℝ] Row n) : Row q →L[ℝ] Row (2*n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => pair (L z) (R z)
    map_add' := by intros; apply halves_ext <;> simp
    map_smul' := by intros; apply halves_ext <;> simp }

theorem frame_mul (A : Mat n r) (B : Mat r q) (z : Row q) :
    frame A (frame B z) = frame (A * B) z := by
  change WithLp.toLp 2 (A *ᵥ B *ᵥ WithLp.ofLp z) = WithLp.toLp 2 ((A*B) *ᵥ WithLp.ofLp z)
  rw [Matrix.mulVec_mulVec]

/-- The reference block frame and its transpose. -/
def block (A B : Mat n r) : Row (2*r) →L[ℝ] Row (2*n) :=
  stack ((frame A).comp (first r)) ((frame B).comp (second r))

@[simp] theorem first_block (A B : Mat n r) (z : Row (2*r)) :
    first n (block A B z) = frame A (first r z) :=
  first_pair _ _

@[simp] theorem second_block (A B : Mat n r) (z : Row (2*r)) :
    second n (block A B z) = frame B (second r z) :=
  second_pair _ _

theorem block_iso (S : CompactSVD M r) (z : Row (2*r)) : ‖block S.U S.V z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_halves, norm_sq_halves z, first_block, second_block, frame_isometry _ S.orthU,
    frame_isometry _ S.orthV]

def dilation (M : Mat n n) : Row (2*n) →L[ℝ] Row (2*n) :=
  stack ((frame M).comp (second n)) ((frame M.transpose).comp (first n))

@[simp] theorem first_dilation (M : Mat n n) (z : Row (2*n)) :
    first n (dilation M z) = frame M (second n z) := first_pair _ _

@[simp] theorem second_dilation (M : Mat n n) (z : Row (2*n)) :
    second n (dilation M z) = frame M.transpose (first n z) := second_pair _ _

/-- The range property needed by the spectral transfer identity, at
every normalization. -/
theorem block_range (S : CompactSVD M r) (a : ℝ) :
    (block S.U S.V).comp
      ((block S.U.transpose S.V.transpose).comp (a • dilation M)) = a • dilation M := by
  have hU : S.U * S.U.transpose * M = M := by
    conv_lhs => enter [2]; rw [S.reconstruct]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S.U, S.orthU, Matrix.mul_one]
    exact S.reconstruct.symm
  have hV : S.V * S.V.transpose * M.transpose = M.transpose := by
    have he : M.transpose = S.V * (Matrix.diagonal S.σ * S.U.transpose) := by
      conv_lhs => rw [S.reconstruct]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [he, Matrix.mul_assoc, ← Matrix.mul_assoc S.V.transpose, S.orthV, Matrix.one_mul]
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]
  congr 1
  apply halves_ext
  · rw [first_block, first_block, first_dilation, frame_mul, frame_mul, hU]
  · rw [second_block, second_block, second_dilation, frame_mul, frame_mul, hV]

/-- Restrict the reference frame to the side of U. -/
theorem first_approximant (S : CompactSVD M r) (inc : Incoherent S μ) :
    let W := (first n).comp (block S.U S.V)
    (∀ c, synth (Recovery.cols n) W c ∈ tangent S) ∧
      ∀ z i, |W z i| ≤ Real.sqrt (μ*r/n) * ‖W z‖ := by
  have he : (first n).comp (block S.U S.V) = (frame S.U).comp (first r) :=
    ContinuousLinearMap.ext (first_block _ _)
  dsimp only
  rw [he]
  exact ⟨(left_reference S inc).approx_synth_mem _, (left_reference S inc).approx_incoherent _⟩

/-- Restrict the reference frame to the side of V. -/
theorem second_approximant (S : CompactSVD M r) (inc : Incoherent S μ) :
    let W := (second n).comp (block S.U S.V)
    (∀ c, synth (Recovery.rows n) W c ∈ tangent S) ∧
      ∀ z i, |W z i| ≤ Real.sqrt (μ*r/n) * ‖W z‖ := by
  have he : (second n).comp (block S.U S.V) = (frame S.V).comp (second r) :=
    ContinuousLinearMap.ext (second_block _ _)
  dsimp only
  rw [he]
  exact ⟨(right_reference S inc).approx_synth_mem _, (right_reference S inc).approx_incoherent _⟩

end Fast.Isometry
