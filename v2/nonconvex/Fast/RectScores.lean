import Fast.RectRecovery

/-!
# Leverage scores of the rectangular outputs
The coordinate bound on every unit vector in a subspace gives the
squared row bound for any orthonormal frame in it. In particular it
applies to each compact SVD of each estimate, including empty frames.
-/
noncomputable section
namespace Fast.Rect
open Finset Recovery Isometry Numerics
open MatrixCompletion (CompactSVD)

variable {a b n q r k : ℕ} {μ : ℝ} {M : MatrixCompletion.Mat a b}
    {S : CompactSVD M r} {X : ℕ → ArrayM a b}

theorem Control.scores {P : Submodule ℝ (Row a)} {A : MatrixCompletion.Mat a r}
    (hc : Control n μ A P) (hμ : 0 ≤ μ)
    {L : MatrixCompletion.Mat a q} (ho : L.transpose * L = 1)
    (hm : ∀ z, frame L z ∈ P) (i : Fin a) :
    (∑ j, L i j ^ 2) ≤ 4 * max (1/(n:ℝ)) (∑ j, A i j ^ 2) ∧
    (∑ j, L i j ^ 2) ≤ 4 * μ * r / a := by
  let x : Row q := WithLp.toLp 2 (L i)
  have hsq : ‖x‖^2 = ∑ j, L i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  rw [← hsq]
  by_cases hx : ‖x‖ = 0
  · rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
    constructor <;> positivity
  have hy : ‖frame L (‖x‖⁻¹ • x)‖ = 1 := by
    rw [frame_isometry L ho,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hx]
  have he : frame L x i = ‖x‖^2 := by
    rw [hsq]
    simp only [sq]
    rfl
  have hz : frame L (‖x‖⁻¹ • x) i = ‖x‖ := by
    rw [map_smul]
    change ‖x‖⁻¹ * frame L x i = _
    rw [he,sq,← mul_assoc,inv_mul_cancel₀ hx,one_mul]
  simpa only [hz,sq_abs] using hc _ (hm _) hy i

private theorem in_columns (A : MatrixCompletion.Mat a b) (x : Row b) :
    frame A x ∈ space (trans (vec A)) := by
  have he : frame A x = ∑ j, x j • line (trans (vec A)) j := by
    ext i
    change coord i (frame A x) = coord i (∑ j, x j • line (trans (vec A)) j)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change ∑ j, A i j * x j = ∑ j, x j * A i j
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private theorem in_frame {A : MatrixCompletion.Mat a b} {L : MatrixCompletion.Mat a q}
    {R : MatrixCompletion.Mat b q} {σ : Fin q → ℝ}
    (he : A * R = L * Matrix.diagonal σ) (hp : ∀ i, 0 < σ i) (z : Row q) :
    frame L z ∈ space (trans (vec A)) := by
  let y : Row q := WithLp.toLp 2 fun i => z i / σ i
  have hy : frame (Matrix.diagonal σ) y = z := by
    ext i
    have eq : frame (Matrix.diagonal σ) y i = σ i * y i := Matrix.mulVec_diagonal σ _ i
    rw [eq]
    exact mul_div_cancel₀ (z i) (hp i).ne'
  have h := in_columns A (frame R y)
  rwa [frame_mul,he,← frame_mul,hy] at h
set_option maxHeartbeats 500000 in
/-- Every compact SVD of an output satisfies the two individual score
bounds as well as the two dimension-specific uniform bounds. -/
theorem Recovers.scores (h : Recovers S μ X) (hμ : 0 ≤ μ) (hk : 0 < k)
    {Y : MatrixCompletion.Mat a b} (he : vec Y = X k) (T : CompactSVD Y q) :
    (∀ i, (∑ j, T.U i j ^ 2) ≤ 4 * max (1/((max a b : ℕ):ℝ)) (∑ j, S.U i j ^ 2) ∧
      (∑ j, T.U i j ^ 2) ≤ 4 * μ * r / a) ∧
    (∀ i, (∑ j, T.V i j ^ 2) ≤ 4 * max (1/((max a b : ℕ):ℝ)) (∑ j, S.V i j ^ 2) ∧
      (∑ j, T.V i j ^ 2) ≤ 4 * μ * r / b) := by
  obtain ⟨_,hl,hr,_⟩ := h.1 k hk
  rw [← he] at hl hr
  have hl' : Y * T.V = T.U * Matrix.diagonal T.σ := by
    conv_lhs => enter [1]; rw [T.reconstruct]
    rw [Matrix.mul_assoc,T.orthV,Matrix.mul_one]
  have hr' : Y.transpose * T.U = T.V * Matrix.diagonal T.σ := by
    conv_lhs => enter [1,1]; rw [T.reconstruct]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,
      Matrix.diagonal_transpose,Matrix.mul_assoc,Matrix.mul_assoc,T.orthU,Matrix.mul_one]
  have hright : ∀ z, frame T.V z ∈ space (vec Y) := by
    intro z
    change frame T.V z ∈ space (trans (vec Y.transpose))
    exact in_frame (A := Y.transpose) (L := T.V) (R := T.U) hr' T.positive z
  have hleft : ∀ z, frame T.U z ∈ space (trans (vec Y)) :=
    in_frame (A := Y) (L := T.U) (R := T.V) hl' T.positive
  exact ⟨hl.scores (L := T.U) hμ T.orthU hleft,
    hr.scores (L := T.V) hμ T.orthV hright⟩

end Fast.Rect
