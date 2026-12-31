import Fast.Oriented
import Fast.NumericsFrame
import Fast.Isometry.Dilation

/-! # Isometric complexification in the two-side indexing of mask traces -/

open Fast.Numerics Fast.Isometry Fast.Recovery Fast.Oriented
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Fast.RawFrames

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

abbrev H (n : ℕ) := EuclideanSpace ℂ (Label n)

variable {n q r : ℕ}

def embed (x : Row (2*n)) : H n := WithLp.toLp 2 fun i => (x (halves n i) : ℂ)

@[simp] theorem embed_apply (x : Row (2*n)) (i : Label n) :
    embed x i = (x (halves n i) : ℂ) := rfl

@[simp] theorem norm_embed (x : Row (2*n)) : ‖embed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (halves n).sum_comp (fun i => ‖x i‖^2)]
  simp

theorem norm_parts (x y : Row (2*n)) :
    ‖embed x + Complex.I • embed y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← (halves n).sum_comp (fun i => ‖x i‖^2), ← (halves n).sum_comp (fun i => ‖y i‖^2),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.add_apply, PiLp.smul_apply, embed_apply, smul_eq_mul, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Real.norm_eq_abs, sq_abs]
  ring

theorem parts (z : H n) : ∃ x y : Row (2*n), z = embed x + Complex.I • embed y := by
  refine ⟨WithLp.toLp 2 (fun i => (z ((halves n).symm i)).re),
    WithLp.toLp 2 (fun i => (z ((halves n).symm i)).im), ?_⟩
  ext i
  change z i = ((z ((halves n).symm (halves n i))).re : ℂ) +
    Complex.I * ((z ((halves n).symm (halves n i))).im : ℂ)
  rw [Equiv.symm_apply_apply,mul_comm Complex.I,Complex.re_add_im]

def complexify (X : Block (2*n) (2*q)) : Matrix (Label n) (Label q) ℂ :=
  Matrix.of fun i j => (X (EuclideanSpace.single (halves q j) 1) (halves n i) : ℂ)

@[simp] theorem complexify_apply (X : Block (2*n) (2*q)) (i : Label n) (j : Label q) :
    complexify X i j = (X (EuclideanSpace.single (halves q j) 1) (halves n i) : ℂ) := rfl

theorem apply_embed (X : Block (2*n) (2*q)) (x : Row (2*q)) :
    (complexify X).toEuclideanLin (embed x) = embed (X x) := by
  have hs : ∑ j, x (halves q j) • EuclideanSpace.single (halves q j) 1 = x := by
    have h := (EuclideanSpace.basisFun (Fin (2*q)) ℝ).sum_repr x
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      ← (halves q).sum_comp (fun i => x i • EuclideanSpace.single i (1:ℝ))] using h
  ext i
  all_goals
    change _ = _
    rw [Matrix.toEuclideanLin_apply, embed_apply]
    conv_rhs => rw [← hs, map_sum]
    have proj_sum (w : Label q → Row (2*n)) :
        (∑ j, w j) (halves n i) = ∑ j, w j (halves n i) :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) (halves n i)) w Finset.univ
    rw [proj_sum]
    simp [Matrix.mulVec,dotProduct,mul_comm]

theorem embed_ext {A B : Matrix (Label n) (Label q) ℂ}
    (he : ∀ x : Row (2*q), A.toEuclideanLin (embed x) = B.toEuclideanLin (embed x)) :
    A = B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x,y,rfl⟩ := parts z
  rw [map_add,map_add,map_smul,map_smul,he,he]

@[simp] theorem complexify_zero (n q : ℕ) :
    complexify (0 : Block (2*n) (2*q)) = 0 := by
  ext i j
  simp

@[simp] theorem complexify_add (X Y : Block (2*n) (2*q)) :
    complexify (X+Y) = complexify X + complexify Y := by
  ext i j
  simp

@[simp] theorem complexify_smul (c : ℝ) (X : Block (2*n) (2*q)) :
    complexify (c • X) = c • complexify X := by
  ext i j
  simp [Complex.real_smul]

@[simp] theorem complexify_one (n : ℕ) :
    complexify (1 : Sq (2*n)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,EuclideanSpace.single_apply,h]

theorem complexify_comp (X : Block (2*n) (2*r)) (Y : Block (2*r) (2*q)) :
    complexify (X.comp Y) = complexify X * complexify Y := by
  apply embed_ext
  intro z
  have hm : (complexify X * complexify Y).toEuclideanLin (embed z) =
      (complexify X).toEuclideanLin ((complexify Y).toEuclideanLin (embed z)) := by
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  rw [hm,apply_embed,apply_embed,apply_embed]
  rfl

@[simp] theorem complexify_mul (X Y : Sq (2*n)) :
    complexify (X*Y) = complexify X * complexify Y := complexify_comp X Y

theorem norm_complexify (X : Block (2*n) (2*q)) : ‖complexify X‖ = ‖X‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖(complexify X).toEuclideanLin z‖ ≤ _
    obtain ⟨x,y,rfl⟩ := parts z
    rw [map_add,map_smul,apply_embed,apply_embed]
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_parts,mul_pow,norm_parts,mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm x) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm y) 2)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h : ‖(complexify X).toEuclideanLin (embed x)‖ ≤ ‖complexify X‖ * ‖embed x‖ :=
      Matrix.l2_opNorm_mulVec (complexify X) (embed x)
    simpa only [apply_embed,norm_embed] using h

def complexifyL (n q : ℕ) : Block (2*n) (2*q) →ₗᵢ[ℝ] Matrix (Label n) (Label q) ℂ where
  toFun := complexify
  map_add' := complexify_add
  map_smul' := complexify_smul
  norm_map' := norm_complexify

theorem complexify_injective : Function.Injective (complexify (n := n) (q := q)) :=
  (complexifyL n q).injective

end Fast.RawFrames
