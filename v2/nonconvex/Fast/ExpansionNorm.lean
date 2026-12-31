import Fast.Expansion
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Operator norm and diagonal cases for the rectangular trace expansions. -/
noncomputable section
namespace Fast.Expansion
open TraceGraph Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical InnerProductSpace

variable {X J 𝕜 : Type} [Fintype X] [Fintype J] [RCLike 𝕜]

/-- The norm of the matrix is bounded by its entrywise energy. -/
theorem norm_sq_le_sum (A : Matrix X J 𝕜) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let S := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hs : 0 ≤ S := by unfold S; positivity
  have h : ‖A‖ ≤ Real.sqrt S := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x =>
      le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    change ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ _
    rw [mul_pow,Real.sq_sqrt hs,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    unfold S
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖x j‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)

theorem norm_sq_le_re_trace (A : Matrix X J 𝕜) :
    ‖A‖ ^ 2 ≤ RCLike.re (Matrix.trace (Aᴴ * A)) := by
  refine (norm_sq_le_sum A).trans_eq ?_
  rw [Matrix.trace_mul_comm,Matrix.trace,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,
    ← starRingEnd_apply, RCLike.mul_conj,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem positive_trace {G : Matrix J J 𝕜} (h : G.PosSemidef) :
    ‖G‖ ≤ RCLike.re (Matrix.trace G) := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [hB]
  change ‖Bᴴ * B‖ ≤ RCLike.re (Matrix.trace (Bᴴ * B))
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  exact norm_sq_le_re_trace B

theorem norm_le_power {G : Matrix J J 𝕜} (h : G.PosSemidef) {k : ℕ} (hk : 0 < k) :
    ‖G‖^k ≤ ‖G^k‖ := by
  rcases (norm_nonneg G).eq_or_lt with he | hpos
  · rw [← he, zero_pow hk.ne']
    exact norm_nonneg _
  have ht : k < 2^k := Nat.lt_two_pow_self
  apply (mul_le_mul_iff_left₀ (pow_pos hpos (2^k-k))).mp
  calc
    _ = ‖G‖^(2^k) := by rw [← pow_add,Nat.add_sub_of_le ht.le]
    _ = ‖G^(2^k)‖ := (IsSelfAdjoint.norm_pow_two_pow
      (show IsSelfAdjoint G from h.1) k).symm
    _ = ‖G^k * G^(2^k-k)‖ := by rw [← pow_add,Nat.add_sub_of_le ht.le]
    _ ≤ _ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_pow_le' G (Nat.sub_pos_of_lt ht)) (norm_nonneg _))

theorem norm_pow_le_trace (A : Matrix X J 𝕜) {k : ℕ} (hk : 0 < k) :
    ‖A‖^(2*k) ≤ RCLike.re (Matrix.trace ((Aᴴ * A)^k)) := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rw [pow_mul,sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact (norm_le_power h hk).trans (positive_trace (h.pow k))

def pinned (A : Matrix X J 𝕜) (o : X) :=
  Matrix.diagonal (fun i => if i = o then (1 : 𝕜) else 0) * A

def sampled (A : Matrix X J 𝕜) (ξ : Mask X) (o : X) :=
  Matrix.diagonal (fun i => (Real.sqrt (1+ξ.val o i) : 𝕜)) * A

omit [Fintype J] in
theorem plain_gram (A : Matrix X J 𝕜) (ξ : Mask X) (o : X) :
    Aᴴ * A = thin A ξ o .plain := by
  change Aᴴ * A = Aᴴ * Matrix.diagonal (fun _ : X => (1 : 𝕜)) * A
  rw [Matrix.diagonal_one,Matrix.mul_one]

omit [Fintype J] in
theorem pin_gram (A : Matrix X J 𝕜) (ξ : Mask X) (o : X) :
    (pinned A o)ᴴ * pinned A o = thin A ξ o .pin := by
  rw [pinned,Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,Matrix.diagonal_mul_diagonal]
  unfold thin
  congr 2
  congr 1
  funext i
  by_cases hi : i = o <;> simp [centerWeight,hi]

omit [Fintype J] in
theorem sample_gram (A : Matrix X J 𝕜) (ξ : Mask X) (o : X)
    (h : ∀ i, 0 ≤ 1 + ξ.val o i) :
    (sampled A ξ o)ᴴ * sampled A ξ o =
      Aᴴ * Matrix.diagonal (fun i => (1 : 𝕜) + scale ξ o i) * A := by
  rw [sampled,Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,Matrix.diagonal_mul_diagonal]
  congr 2
  congr 1
  funext i
  simp [scale,← sq,← RCLike.ofReal_pow,Real.sq_sqrt (h i)]

theorem plain_blocks (A : Matrix X X 𝕜) (W : Matrix X J 𝕜)
    (ξ : Mask X) (o : X) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (((A * W)ᴴ * (A * W))^k) =
      Matrix.trace (blocks A (W * Wᴴ) ξ o (List.replicate k .plain)) := by
  rw [plain_gram (A*W) ξ o]
  simpa using trace_thin A W ξ o (cs := List.replicate k .plain) (by simp [hk.ne'])

theorem pin_blocks (A : Matrix X X 𝕜) (W : Matrix X J 𝕜)
    (ξ : Mask X) (o : X) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (((pinned (A * W) o)ᴴ * pinned (A * W) o)^k) =
      Matrix.trace (blocks A (W * Wᴴ) ξ o (List.replicate k .pin)) := by
  rw [pin_gram (A*W) ξ o]
  simpa using trace_thin A W ξ o (cs := List.replicate k .pin) (by simp [hk.ne'])

theorem sampled_blocks (A : Matrix X X 𝕜) (W : Matrix X J 𝕜)
    (ξ : Mask X) (o : X) (h : ∀ i, 0 ≤ 1 + ξ.val o i) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (((sampled (A * W) ξ o)ᴴ * sampled (A * W) ξ o)^k) =
      ∑ a : Fin k → Bool, Matrix.trace (blocks A (W * Wᴴ) ξ o (marks a)) := by
  rw [sample_gram _ _ _ h,sampled_matrix]
  apply sum_congr rfl
  intro a _
  apply trace_thin
  intro hnil
  have hm := marks_length a
  rw [hnil,List.length_nil] at hm
  omega

/-- The ambient operator with a single retained row tests precisely
that row's Euclidean norm, including for empty column spaces. -/
theorem pinned_norm_sq (A : Matrix X J 𝕜) (o : X) :
    ‖pinned A o‖^2 = ∑ j, ‖A o j‖^2 := by
  apply le_antisymm
  · refine (norm_sq_le_sum _).trans_eq ?_
    rw [Finset.sum_eq_single o]
    · simp [pinned,Matrix.diagonal_mul]
    · intro i _ hi
      simp [pinned,Matrix.diagonal_mul,hi]
    · simp
  · let x := EuclideanSpace.single o (1 : 𝕜)
    have h := Matrix.l2_opNorm_mulVec (pinned A o)ᴴ x
    rw [Matrix.l2_opNorm_conjTranspose,show ‖x‖ = 1 by simp [x],mul_one] at h
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_congr rfl
    intro j _
    change _ = ‖∑ i, ((pinned A o)ᴴ) j i * x i‖^2
    simp [x,EuclideanSpace.single_apply,Matrix.conjTranspose_apply,pinned,Matrix.diagonal_mul]

end Fast.Expansion
