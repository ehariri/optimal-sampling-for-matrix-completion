import MatrixCompletion.Foundations

/-! # Isometric lifts and transfer of observed entries

Isometries preserve the full dual range of the nuclear norm. This applies
to every competing matrix, without any assumption about its rank.
-/

namespace MatrixCompletion.Leverage
open Matrix Finset CandesRecht

variable {N M n m k : ℕ} {A : Mat N n} {B : Mat M m}

open private energy energy_nonneg frame_pair frame_block_energy from MatrixCompletion.Foundations

private theorem contractions (hA : A.transpose * A = 1) :
    OperatorNormLE A 1 ∧ OperatorNormLE A.transpose 1 := by
  constructor
  · refine ⟨zero_le_one, fun x => ?_⟩
    have h : energy (A *ᵥ x) = energy x := by
      simp only [energy, frame_pair, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    simpa [energy, dotProduct, Matrix.mulVec, pow_two] using h.le
  · refine ⟨zero_le_one, fun x => ?_⟩
    have h : energy x = energy (A.transpose *ᵥ x) +
        energy (x - A *ᵥ (A.transpose *ᵥ x)) := by
      simpa only [add_sub_cancel] using frame_block_energy A hA (A.transpose *ᵥ x) x
    have bound : energy (A.transpose *ᵥ x) ≤ energy x :=
      h.symm ▸ le_add_of_nonneg_right (energy_nonneg _)
    simpa [energy, dotProduct, Matrix.mulVec, pow_two] using bound

private theorem contraction_mul {X : Mat n m} (hA : OperatorNormLE A 1)
    (hX : OperatorNormLE X 1) : OperatorNormLE (A * X) 1 := by
  refine ⟨zero_le_one, fun x => ?_⟩
  have bound : energy ((A * X) *ᵥ x) ≤ energy x := by
    rw [← Matrix.mulVec_mulVec]
    refine le_trans (b := energy (X *ᵥ x)) ?_ ?_
    · simpa [energy, dotProduct, Matrix.mulVec, pow_two] using hA.2 (X *ᵥ x)
    · simpa [energy, dotProduct, Matrix.mulVec, pow_two] using hX.2 x
  simpa [energy, dotProduct, Matrix.mulVec, pow_two] using bound

private theorem lift_adjoint (W : Mat N M) (X : Mat n m) :
    frobeniusInner W (A * X * B.transpose) = frobeniusInner (A.transpose * W * B) X := by
  change (W * (A * X * B.transpose).transpose).trace =
    (A.transpose * W * B * X.transpose).trace
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A.transpose]
  simp only [Matrix.mul_assoc]

private theorem compress_lift (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (X : Mat n m) : A.transpose * (A * X * B.transpose) * B = X := by
  rw [← Matrix.mul_assoc A.transpose, ← Matrix.mul_assoc A.transpose, hA,
    Matrix.one_mul, Matrix.mul_assoc, hB, Matrix.mul_one]

/-- Isometric row and column embeddings preserve the nuclear norm. -/
theorem nuclearNorm_isometry (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (X : Mat n m) : nuclearNorm (A * X * B.transpose) = nuclearNorm X := by
  obtain ⟨ha,hat⟩ := contractions hA
  obtain ⟨hb,hbt⟩ := contractions hB
  unfold nuclearNorm
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨A.transpose * W * B, contraction_mul (contraction_mul hat hW) hb, lift_adjoint W X⟩
  · rintro ⟨W,hW,rfl⟩
    refine ⟨A * W * B.transpose, contraction_mul (contraction_mul ha hW) hbt, ?_⟩
    rw [lift_adjoint, compress_lift hA hB]

/-- Every original competitor gives a lifted competitor. If the lifted
matrix is uniquely recovered, so is the original under the projected draws. -/
theorem recovery_pullback {Z : Mat n m} (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (π : Entry N M → Entry n m) (f : Fin k → Entry N M)
    (locality : ∀ (X : Mat n m) (e : Entry N M),
      X (π e).1 (π e).2 = Z (π e).1 (π e).2 →
      (A * X * B.transpose) e.1 e.2 = (A * Z * B.transpose) e.1 e.2)
    (hit : UniqueRecovery (univ.image f) (A * Z * B.transpose)) :
    UniqueRecovery (univ.image (π ∘ f)) Z := by
  intro X agree ne
  rw [← nuclearNorm_isometry hA hB Z, ← nuclearNorm_isometry hA hB X]
  apply hit
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact locality X _ (agree _ (mem_image_of_mem (π ∘ f) hi))
  · intro eq
    apply ne
    rw [← compress_lift hA hB X, eq, compress_lift hA hB]

end MatrixCompletion.Leverage
