import MatrixCompletion.NAModel

/-! # Exact completion from entire rows and columns

If the selected rows of each singular frame span the latent space, the
observed cross determines the target among all rank-r matrices. The argument
uses left inverses of the selected frames and permits repeated indices.
-/

namespace MatrixCompletion.Nonadaptive
open Matrix Finset

variable {n m r t u : ℕ} {X Y : Mat n m}

/-- Each coordinate row is a linear combination of the selected rows. -/
private theorem left_inverse (U : Mat n r) (rows : Fin t → Fin n)
    (hu : Submodule.span ℝ (Set.range (fun i => U (rows i))) = ⊤) :
    ∃ P : Mat r t, P * U.submatrix rows id = 1 := by
  have repr (i : Fin r) : ∃ w : Fin t → ℝ,
      ∑ j, w j • U (rows j) = (1 : Mat r r) i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [hu]; exact Submodule.mem_top
  choose w hw using repr
  refine ⟨Matrix.of w, ?_⟩
  ext i j
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hw i) j

/-- If the left factor is invertible on the selected rows and the right factor
is invertible on the selected columns, every competing factorization with the
same inner dimension gives the same product. -/
private theorem cross_factors (rows : Fin t → Fin n) (cols : Fin u → Fin m)
    (U W : Mat n r) (V Z : Mat r m) (P : Mat r t) (Q : Mat u r)
    (hp : P * U.submatrix rows id = 1) (hq : V.submatrix id cols * Q = 1)
    (row_eq : (U * V).submatrix rows id = (W * Z).submatrix rows id)
    (col_eq : (U * V).submatrix id cols = (W * Z).submatrix id cols) :
    U * V = W * Z := by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.submatrix_id_id] at row_eq col_eq
  let A := P * W.submatrix rows id
  let B := Z.submatrix id cols * Q
  have left : U = W * B := by
    have h := congrArg (fun M => M * Q) col_eq
    simpa only [Matrix.mul_assoc, hq, Matrix.mul_one, B] using h
  have right : V = A * Z := by
    have h := congrArg (fun M => P * M) row_eq
    simpa only [← Matrix.mul_assoc, hp, Matrix.one_mul, A] using h
  have ab : A * B = 1 := by
    rw [left, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id, ← Matrix.mul_assoc] at hp
    exact hp
  have ba : B * A = 1 := Matrix.mul_eq_one_comm.mp ab
  rw [left, right, Matrix.mul_assoc, ← Matrix.mul_assoc B, ba, Matrix.one_mul]

/-- Two compact rank-r factorizations agreeing on the sampled rows and columns
represent the same matrix when both sampled frames of the first span. -/
theorem cross_unique (S : CompactSVD X r) (T : CompactSVD Y r)
    (rows : Fin t → Fin n) (cols : Fin u → Fin m)
    (hu : Submodule.span ℝ (Set.range (fun i => S.U (rows i))) = ⊤)
    (hv : Submodule.span ℝ (Set.range (fun i => S.V (cols i))) = ⊤)
    (row_eq : ∀ i j, X (rows i) j = Y (rows i) j)
    (col_eq : ∀ i j, X i (cols j) = Y i (cols j)) :
    X = Y := by
  obtain ⟨P,hP⟩ := left_inverse S.U rows hu
  obtain ⟨Q,hQ⟩ := left_inverse S.V cols hv
  let D := Matrix.diagonal (fun i => (S.σ i)⁻¹)
  rw [S.reconstruct, T.reconstruct]
  apply cross_factors rows cols _ _ _ _ (D * P) Q.transpose
  · rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.mul_assoc D, ← Matrix.mul_assoc P, hP, Matrix.one_mul]
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp [fun i => (S.positive i).ne']
  · simpa only [Matrix.transpose_mul, Matrix.transpose_submatrix, Matrix.transpose_one]
      using congrArg Matrix.transpose hQ
  · rw [← S.reconstruct, ← T.reconstruct]
    exact Matrix.ext row_eq
  · rw [← S.reconstruct, ← T.reconstruct]
    exact Matrix.ext col_eq


/-- A mask containing a spanning cross uniquely identifies the target among
all rank-r matrices. The indices need not be distinct within each list. -/
theorem cross_recovery (S : CompactSVD X r)
    (rows : Fin t → Fin n) (cols : Fin u → Fin m)
    (hu : Submodule.span ℝ (Set.range (fun i => S.U (rows i))) = ⊤)
    (hv : Submodule.span ℝ (Set.range (fun i => S.V (cols i))) = ⊤)
    {Ω : Sample n m} (hrows : ∀ i j, (rows i,j) ∈ Ω) (hcols : ∀ i j, (i,cols j) ∈ Ω) :
    SameRankUnique r Ω X := by
  intro Y T agree
  exact (cross_unique S T rows cols hu hv
    (fun i j => (agree _ (hrows i j)).symm)
    (fun i j => (agree _ (hcols i j)).symm)).symm


noncomputable section
open Minimax MeasureTheory Classical
attribute [local instance] rectMatSpace rectMatSingleton

/-- Select a rank-r completion if one exists. The data determine the choice,
even when the unknown target is presented by different factorizations. -/
private def rankChoice (r : ℕ) (Ω : Sample n m) (D : Mat n m) : Mat n m :=
  if h : ∃ Z : Mat n m, Nonempty (CompactSVD Z r) ∧ AgreesOn Ω Z D then h.choose else 0

private theorem rankChoice_correct (S : CompactSVD X r) {Ω : Sample n m}
    (uniq : SameRankUnique r Ω X) : rankChoice r Ω (sampleProj Ω X) = X := by
  have obs : AgreesOn Ω X (sampleProj Ω X) := by
    rintro ⟨i,j⟩ h
    simp [sampleProj,h]
  have ex : ∃ Z : Mat n m, Nonempty (CompactSVD Z r) ∧ AgreesOn Ω Z (sampleProj Ω X) :=
    ⟨X,⟨S⟩,obs⟩
  rw [rankChoice, dif_pos ex]
  obtain ⟨⟨T⟩,agree⟩ := ex.choose_spec
  exact uniq _ T (fun e he => (agree e he).trans (obs e he).symm)

/-- This single decoder uses only the mask, observed entries and target rank. -/
def rankDecoder (n m r : ℕ) : RectDecoder (Sample n m) n m :=
  fun Ω D => ⟨Measure.dirac (rankChoice r Ω D), inferInstance⟩

theorem rankDecoder_risk {w : Weight n m} (hw : IsLaw w) (S : CompactSVD X r) :
    maskRisk w (rankDecoder n m r) X ≤ 1 - chance w (fun Ω => SameRankUnique r Ω X) := by
  unfold chance maskRisk rectRecordRisk
  conv_rhs => lhs; rw [← hw.2]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro Ω _
  by_cases h : SameRankUnique r Ω X
  · have mass :
        (rankDecoder n m r Ω (sampleProj Ω X) : Measure (Mat n m)).real {X} = 1 := by
      change (Measure.dirac (rankChoice r Ω (sampleProj Ω X)) {X}).toReal = 1
      rw [rankChoice_correct S h, Measure.dirac_apply_of_mem (Set.mem_singleton X),
        ENNReal.toReal_one]
    rw [id_eq, mass, if_pos h, sub_self, mul_zero, sub_self]
  · rw [if_neg h, sub_zero]
    exact mul_le_of_le_one_right (hw.1 Ω) (sub_le_self _ measureReal_nonneg)

/-- One and the same decoder attains the identifiability bound on every
rank-r input. It need not know the sampling distribution. -/
theorem rank_decision (r : ℕ) {w : Weight n m} (hw : IsLaw w) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X : Mat n m, CompactSVD X r →
      maskRisk w A X ≤ 1 - chance w (fun Ω => SameRankUnique r Ω X) :=
  ⟨rankDecoder n m r, fun _ S => rankDecoder_risk hw S⟩

end
end MatrixCompletion.Nonadaptive
