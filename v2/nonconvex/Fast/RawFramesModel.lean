import Fast.RawFramesBasic
import Fast.RawTests
import Fast.WindowsSpectral

/-!
# The true complex frame in the raw moment theorem

All labels use the same real compact SVD, embedded in the complex
two-sided space. The Fourier multipliers can therefore be complex
without changing the incoherence or introducing a rank loss.
-/

open Fast.Numerics Fast.Isometry Fast.Oriented Fast.Expansion Fast.Windows
open Fast.Recovery (Row)
open MatrixCompletion (CompactSVD Incoherent)
open ContinuousLinearMap
open scoped Classical Matrix Matrix.Norms.L2Operator InnerProductSpace InnerProduct
noncomputable section
namespace Fast.RawFrames
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {n r q K : ℕ} {M : MatrixCompletion.Mat n n} {μ p θ : ℝ}

def W (S : CompactSVD M r) := complexify (block S.U S.V)

def u (S : CompactSVD M r) (i : Label n) : H r :=
  WithLp.toLp 2 fun j => W S i j

@[simp] theorem u_apply (S : CompactSVD M r) (i : Label n) (j : Label r) :
    u S i j = W S i j := rfl

theorem adjoint_entry (X : Block (2*n) (2*q)) (i : Label n) (j : Label q) :
    (X†) (EuclideanSpace.single (halves n i) 1) (halves q j) =
      X (EuclideanSpace.single (halves q j) 1) (halves n i) := by
  simpa only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    map_one,one_mul,conj_trivial] using
    adjoint_inner_right X (EuclideanSpace.single (halves q j) 1)
      (EuclideanSpace.single (halves n i) 1)

theorem complexify_adjoint (X : Block (2*n) (2*q)) :
    complexify (X†) = (complexify X)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply,complexify_apply,complexify_apply,adjoint_entry]
  exact (Complex.conj_ofReal _).symm

theorem block_transpose (U V : MatrixCompletion.Mat n r) :
    block U.transpose V.transpose = (block U V)† := by
  rw [eq_adjoint_iff]
  intro x y
  rw [inner_halves,inner_halves x,first_block,first_block,second_block,second_block,
    frame_inner,frame_inner V.transpose,Matrix.transpose_transpose,Matrix.transpose_transpose]

theorem row_eq (S : CompactSVD M r) (i : Label n) :
    u S i = embed (block S.U.transpose S.V.transpose (EuclideanSpace.single (halves n i) 1)) := by
  ext j
  rw [u_apply,W,complexify_apply,embed_apply,block_transpose,adjoint_entry]

theorem norm_row (U : MatrixCompletion.Mat n r) (i : Fin n) :
    ‖frame U.transpose (EuclideanSpace.single i 1)‖^2 = ∑ j, U i j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs,sq_abs]
  change (∑ k, U.transpose j k * EuclideanSpace.single i (1:ℝ) k)^2 = _
  simp [EuclideanSpace.single_apply]

theorem leverage (S : CompactSVD M r) (inc : Incoherent S μ) (i : Label n) :
    ‖u S i‖^2 ≤ μ*r/n := by
  rw [row_eq,norm_embed,norm_sq_halves,first_block,second_block]
  cases i with
  | inl i =>
    have h₁ : first n (EuclideanSpace.single (halves n (.inl i)) 1) = EuclideanSpace.single i 1 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inl j)) = _
      simp [EuclideanSpace.single_apply]
    have h₂ : second n (EuclideanSpace.single (halves n (.inl i)) 1) = 0 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inr j)) = 0
      simp [EuclideanSpace.single_apply]
    rw [h₁,h₂,map_zero,norm_zero,norm_row]
    simpa using inc.1 i
  | inr i =>
    have h₁ : first n (EuclideanSpace.single (halves n (.inr i)) 1) = 0 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inl j)) = 0
      simp [EuclideanSpace.single_apply]
    have h₂ : second n (EuclideanSpace.single (halves n (.inr i)) 1) = EuclideanSpace.single i 1 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inr j)) = _
      simp [EuclideanSpace.single_apply]
    rw [h₁,h₂,map_zero,norm_zero,norm_row]
    simpa using inc.2 i

theorem W_iso (S : CompactSVD M r) (z : H r) : ‖(W S).toEuclideanLin z‖ = ‖z‖ := by
  obtain ⟨x,y,rfl⟩ := parts z
  rw [W,map_add,map_smul,apply_embed,apply_embed]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_parts,norm_parts,block_iso S,block_iso S]

theorem row_inner (S : CompactSVD M r) (i : Label n) (z : H r) :
    ⟪u S i,z⟫_ℂ = (W S).toEuclideanLin z i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin_apply]
  apply Finset.sum_congr rfl
  intro j _
  change z j * star (W S i j) = W S i j * z j
  rw [mul_comm]
  exact congrArg (· * z j) (Complex.conj_ofReal _)

theorem bessel (S : CompactSVD M r) (z : H r) :
    (∑ i, ‖⟪u S i,z⟫_ℂ‖^2) = ‖z‖^2 := by
  simp_rw [row_inner]
  rw [← EuclideanSpace.norm_sq_eq,W_iso]

theorem family (S : CompactSVD M r) (hμ : 0 ≤ μ) (inc : Incoherent S μ) :
    Cycle.Family (fun i => Cycle.gram ℂ (u S i)) (μ*r/n) :=
  Cycle.Family.of_frame _ (by positivity) (leverage S inc) (fun z => (bessel S z).le)

theorem rank (hn : 0 < n) (hμ : 1 ≤ μ) :
    (Module.finrank ℂ (H r) : ℝ) ≤ 2*n*(μ*r/n) := by
  simp only [H,finrank_euclideanSpace]
  simp only [Label,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  calc
    _ = 2 * (r:ℝ) := by ring
    _ ≤ 2 * (μ*r) := by nlinarith only [mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    _ = _ := by field_simp

theorem model (S : CompactSVD M r) (hn : 0 < n) (hμ : 1 ≤ μ) (inc : Incoherent S μ)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : 32 * (K:ℝ) * ((μ*r/n)/p) ≤ θ^2)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : Raw.Model ℂ (u S) K (μ*r/n) p θ :=
  ⟨family S (zero_le_one.trans hμ) inc,rank hn hμ,hp,hp',hs,hθ,hθ'⟩

theorem gram (S : CompactSVD M r) : W S * (W S)ᴴ = gramBlock (𝕜 := ℂ) (u S) := by
  ext i j
  change (W S * (W S)ᴴ) i j = ⟪u S i,u S j⟫_ℂ
  rw [row_inner, Matrix.mul_apply]
  change _ = ∑ k, W S i k * W S j k
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.conjTranspose_apply]
  exact congrArg (W S i k * ·) (Complex.conj_ofReal _)

theorem support_left (S : CompactSVD M r) :
    gramBlock (𝕜 := ℂ) (u S) * complexify (dilation M) = complexify (dilation M) := by
  rw [← gram,W,← complexify_adjoint,← block_transpose,Matrix.mul_assoc,
    ← complexify_comp,← complexify_comp]
  exact congrArg complexify (by simpa using block_range S 1)

theorem support_right (S : CompactSVD M r) :
    complexify (dilation M) * gramBlock (𝕜 := ℂ) (u S) = complexify (dilation M) := by
  have h := congrArg Matrix.conjTranspose (support_left S)
  have hs : (dilation M)† = dilation M := (dilation_self M).star_eq
  rw [Matrix.conjTranspose_mul,← complexify_adjoint,hs,← gram,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,gram] at h
  exact h

end Fast.RawFrames
