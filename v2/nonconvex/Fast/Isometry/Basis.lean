import Mathlib

/-!
This module adapts the finite matrix-completion proof accompanying E. Hariri,
*Optimal Matrix Completion* (arXiv:2611.40571). The dependency subset for
tangent isometry is kept here so the project builds independently.

Original modules: Foundations, RankOne, LocalIsometry, SparseFluctuations, ReferenceDrift, DegreeTwoEntries.
-/

namespace MatrixCompletion

open scoped BigOperators
noncomputable section

abbrev Mat (n₁ n₂ : ℕ) := Matrix (Fin n₁) (Fin n₂) ℝ
abbrev Entry (n₁ n₂ : ℕ) := Fin n₁ × Fin n₂
abbrev Sample (n₁ n₂ : ℕ) := Finset (Entry n₁ n₂)

/-- A compact SVD with exactly `r` positive singular values. -/
structure CompactSVD {n₁ n₂ : ℕ} (M : Mat n₁ n₂) (r : ℕ) where
  U : Mat n₁ r
  V : Mat n₂ r
  σ : Fin r → ℝ
  orthU : U.transpose * U = 1
  orthV : V.transpose * V = 1
  positive : ∀ k, 0 < σ k
  reconstruct : M = U * Matrix.diagonal σ * V.transpose

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

/-- Row leverage bounds for the left and right singular subspaces. -/
def Incoherent (S : CompactSVD M r) (μ : ℝ) : Prop :=
  (∀ i, (∑ k, (S.U i k) ^ 2) ≤ μ * r / n₁) ∧
  (∀ j, (∑ k, (S.V j k) ^ 2) ≤ μ * r / n₂)

def frobeniusInner (A B : Mat n₁ n₂) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

def frobeniusNorm (A : Mat n₁ n₂) : ℝ :=
  Real.sqrt (frobeniusInner A A)

/-- The induced Euclidean operator norm is at most `b`. -/
def OperatorNormLE (A : Mat n₁ n₂) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : Fin n₂ → ℝ,
    (∑ i, (∑ j, A i j * x j) ^ 2) ≤ b ^ 2 * ∑ j, (x j) ^ 2

def sampleProj (Ω : Sample n₁ n₂) (A : Mat n₁ n₂) : Mat n₁ n₂ :=
  fun i j => if (i, j) ∈ Ω then A i j else 0

/-- Probability mass of this particular mask under independent Bernoulli(p) draws. -/
def bernoulliWeight (p : ℝ) (Ω : Sample n₁ n₂) : ℝ :=
  p ^ Ω.card * (1 - p) ^ (n₁ * n₂ - Ω.card)

theorem bernoulliWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (Ω : Sample n₁ n₂) :
    0 ≤ bernoulliWeight p Ω :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem sum_bernoulliWeight (p : ℝ) : ∑ Ω : Sample n₁ n₂, bernoulliWeight p Ω = 1 := by
  simpa [bernoulliWeight, Entry, add_sub_cancel] using
    Fintype.sum_pow_mul_eq_add_pow (Entry n₁ n₂) p (1 - p)

def eventProbability (p : ℝ) (E : Sample n₁ n₂ → Prop) : ℝ := by
  classical
  exact ∑ Ω : Sample n₁ n₂, if E Ω then bernoulliWeight p Ω else 0

def tangentProj (S : CompactSVD M r) (X : Mat n₁ n₂) : Mat n₁ n₂ :=
  let P := S.U * S.U.transpose; let Q := S.V * S.V.transpose; P * X + X * Q - P * X * Q

def tangentPerpProj (S : CompactSVD M r) (X : Mat n₁ n₂) : Mat n₁ n₂ :=
  X - tangentProj S X

namespace Recht

theorem tangentPerp_factor (S : CompactSVD M r) (X : Mat n₁ n₂) :
    tangentPerpProj S X = (1 - S.U * S.U.transpose) * X * (1 - S.V * S.V.transpose) := by
  simp only [tangentPerpProj, tangentProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel

end Recht

def bernoulliSample (p : ℝ) (Ω : Sample n₁ n₂) (Z : Mat n₁ n₂) : Mat n₁ n₂ :=
  p⁻¹ • sampleProj Ω Z

def tangentProjectionHom (S : CompactSVD M r) : Mat n₁ n₂ →ₗ[ℝ] Mat n₁ n₂ where
  toFun := tangentProj S
  map_add' _ _ := by simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by simp only [tangentProj, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, RingHom.id_apply]

def tangentError (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) (Z : Mat n₁ n₂) :=
  tangentProj S (bernoulliSample p Ω Z) - tangentProj S Z

theorem tangentProj_idem (S : CompactSVD M r) (Z : Mat n₁ n₂) :
    tangentProj S (tangentProj S Z) = tangentProj S Z := by
  let P := S.U * S.U.transpose; let Q := S.V * S.V.transpose
  have hP (X : Mat n₁ n₂) : P * (P * X) = P * X := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc S.U, ← Matrix.mul_assoc S.U.transpose, S.orthU, Matrix.one_mul]
  have hQ : Q * Q = Q := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.V.transpose, S.orthV, Matrix.one_mul]
  change P * (P * Z + Z * Q - P * Z * Q) + (P * Z + Z * Q - P * Z * Q) * Q -
    P * (P * Z + Z * Q - P * Z * Q) * Q = P * Z + Z * Q - P * Z * Q
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hP, hQ]; abel

namespace CandesRecht
open Matrix

private theorem frame_pair {n k : ℕ} (U : Mat n k) (a : Fin k → ℝ) (x : Fin n → ℝ) :
    dotProduct (U *ᵥ a) x = dotProduct a (U.transpose *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem perp_selfAdjoint (S : CompactSVD M r) (A B : Mat n₁ n₂) :
    frobeniusInner (tangentPerpProj S A) B = frobeniusInner A (tangentPerpProj S B) := by
  change (tangentPerpProj S A * B.transpose).trace = (A * (tangentPerpProj S B).transpose).trace
  simp only [Recht.tangentPerp_factor, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (1 - S.U * S.U.transpose)]; simp only [Matrix.mul_assoc]

end CandesRecht

/-! ## Leverage of a single entry in the tangent space -/

theorem frobeniusNorm_sq (Z : Mat n₁ n₂) : frobeniusNorm Z ^ 2 = frobeniusInner Z Z :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem abs_frobeniusInner_le (A B : Mat n₁ n₂) :
    |frobeniusInner A B| ≤ frobeniusNorm A * frobeniusNorm B := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change frobeniusInner A B ^ 2 ≤ (frobeniusNorm A * frobeniusNorm B) ^ 2
  rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq]
  simpa only [Fintype.sum_prod_type, sq, frobeniusInner] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e : Entry n₁ n₂ => A e.1 e.2) (fun e => B e.1 e.2)

theorem tangentProj_selfAdjoint (S : CompactSVD M r) (A B : Mat n₁ n₂) :
    frobeniusInner (tangentProj S A) B = frobeniusInner A (tangentProj S B) := by
  have h := CandesRecht.perp_selfAdjoint S A B
  simp only [tangentPerpProj, frobeniusInner, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib] at h ⊢
  linarith

theorem projectedEntry_pairing (S : CompactSVD M r) (i : Fin n₁) (j : Fin n₂) (Z : Mat n₁ n₂) :
    frobeniusInner (tangentProj S (Matrix.single i j 1)) Z = tangentProj S Z i j := by
  rw [tangentProj_selfAdjoint]; simp [frobeniusInner, Matrix.single, ite_and, ite_mul]

theorem projectedEntry_energy_le (S : CompactSVD M r) {μ : ℝ} (hμ : Incoherent S μ)
    (i : Fin n₁) (j : Fin n₂) :
    frobeniusNorm (tangentProj S (Matrix.single i j 1)) ^ 2 ≤ μ * r / n₁ + μ * r / n₂ := by
  rw [frobeniusNorm_sq, projectedEntry_pairing, tangentProj_idem]
  have key : tangentProj S (Matrix.single i j 1) i j = (∑ k, S.U i k ^ 2) + (∑ k, S.V j k ^ 2) -
      (∑ k, S.U i k ^ 2) * ∑ k, S.V j k ^ 2 := by
    simp [tangentProj, Matrix.mul_apply, Matrix.single, ite_and, pow_two]
  linarith [hμ.1 i, hμ.2 j, show 0 ≤ (∑ k, S.U i k ^ 2) * ∑ k, S.V j k ^ 2 by positivity]

theorem tangentError_rankOne_sum (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂)
    (Z : Mat n₁ n₂) (hZ : tangentProj S Z = Z) :
    tangentError S p Ω Z = ∑ i, ∑ j,
      (((if (i,j) ∈ Ω then p⁻¹ else 0) - 1) *
        frobeniusInner (tangentProj S (Matrix.single i j 1)) Z) •
          tangentProj S (Matrix.single i j 1) := by
  change tangentProjectionHom S (bernoulliSample p Ω Z) - tangentProjectionHom S Z = _
  rw [← map_sub, Matrix.matrix_eq_sum_single (bernoulliSample p Ω Z - Z)]; simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [projectedEntry_pairing, hZ]
  change _ = _ • tangentProjectionHom S _; rw [← map_smul, Matrix.smul_single]
  by_cases he : (i, j) ∈ Ω <;> simp [bernoulliSample, sampleProj, he, sub_mul]

/-! ## The tangent sampling operator -/
namespace SampleReuse

def tangentSpace (S : CompactSVD M r) : Submodule ℝ (Mat n₁ n₂) where
  carrier := {Z | tangentProj S Z = Z}
  zero_mem' := (tangentProjectionHom S).map_zero
  add_mem' hA hB := ((tangentProjectionHom S).map_add _ _).trans (congrArg₂ (· + ·) hA hB)
  smul_mem' c _ hZ := ((tangentProjectionHom S).map_smul c _).trans (congrArg (c • ·) hZ)

end SampleReuse
end
end MatrixCompletion

namespace MatrixCompletion.LocalIsometryProof

open scoped BigOperators Matrix
noncomputable section

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

def entryVector (Z : Mat n₁ n₂) (a : Fin (n₁ * n₂)) : ℝ :=
  let e := finProdFinEquiv.symm a; Z e.1 e.2

def entryMatrix (x : Fin (n₁ * n₂) → ℝ) : Mat n₁ n₂ :=
  fun i j => x (finProdFinEquiv (i,j))

theorem entryVector_entryMatrix (x : Fin (n₁ * n₂) → ℝ) :
    entryVector (entryMatrix x) = x :=
  funext fun a => congrArg x (finProdFinEquiv.apply_symm_apply a)

theorem entryVector_dot (A B : Mat n₁ n₂) :
    dotProduct (entryVector A) (entryVector B) = frobeniusInner A B := by
  unfold dotProduct; rw [← finProdFinEquiv.sum_comp]
  simp [entryVector, Fintype.sum_prod_type, frobeniusInner]

def projectedEntry (S : CompactSVD M r) (e : Entry n₁ n₂) : Mat n₁ n₂ :=
  tangentProj S (Matrix.single e.1 e.2 1)

def entryOuter (S : CompactSVD M r) (e : Entry n₁ n₂) : Mat (n₁*n₂) (n₁*n₂) :=
  let v := entryVector (projectedEntry S e); Matrix.vecMulVec v v

theorem entryOuter_mulVec (S : CompactSVD M r) (e : Entry n₁ n₂) (Z : Mat n₁ n₂) :
    entryOuter S e *ᵥ entryVector Z =
      frobeniusInner (projectedEntry S e) Z • entryVector (projectedEntry S e) := by
  rw [entryOuter, Matrix.vecMulVec_mulVec, entryVector_dot]; funext a; exact mul_comm _ _

theorem tangentProj_contraction (S : CompactSVD M r) (Z : Mat n₁ n₂) :
    frobeniusNorm (tangentProj S Z) ≤ frobeniusNorm Z := by
  have h := (le_abs_self _).trans (abs_frobeniusInner_le (tangentProj S Z) Z)
  rw [show frobeniusInner (tangentProj S Z) Z = frobeniusNorm (tangentProj S Z)^2 by
    rw [frobeniusNorm_sq, ← tangentProj_selfAdjoint S (tangentProj S Z), tangentProj_idem]] at h
  nlinarith [show 0 ≤ frobeniusNorm Z from Real.sqrt_nonneg _,
    sq_nonneg (frobeniusNorm (tangentProj S Z) - frobeniusNorm Z)]

theorem entryVector_energy (Z : Mat n₁ n₂) :
    (∑ a, entryVector Z a ^ 2) = frobeniusNorm Z ^ 2 := by
  rw [frobeniusNorm_sq]; simpa only [sq, dotProduct] using entryVector_dot Z Z

end
end MatrixCompletion.LocalIsometryProof

namespace MatrixCompletion.LocalIsometryProof
open scoped BigOperators Matrix
noncomputable section

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

/-- The centered tangent sampling operator as a sum of rank-one matrices over the entries. -/
def centeredSum (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) : Mat (n₁*n₂) (n₁*n₂) :=
  ∑ e : Entry n₁ n₂, (((if e ∈ Ω then 1 else 0 : ℝ) - p) / p) • entryOuter S e

theorem centeredSum_mulVec (S : CompactSVD M r) {p : ℝ} (hp : 0 < p) (Ω : Sample n₁ n₂)
    (Z : Mat n₁ n₂) :
    centeredSum S p Ω *ᵥ entryVector Z = entryVector (tangentError S p Ω (tangentProj S Z)) := by
  rw [centeredSum, Matrix.sum_mulVec, tangentError_rankOne_sum _ _ _ _ (tangentProj_idem S Z)]
  funext a
  simp only [entryVector, Finset.sum_apply, Matrix.sum_apply, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ((if e ∈ Ω then 1 else 0 : ℝ) - p) / p = (if e ∈ Ω then p⁻¹ else 0) - 1 := by
    by_cases h : e ∈ Ω <;> simp [h, div_eq_mul_inv, sub_mul, hp.ne']
  simp only [hs, Matrix.smul_mulVec, entryOuter_mulVec, projectedEntry, projectedEntry_pairing,
    tangentProj_idem, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, entryVector, mul_assoc]

theorem tangentError_le_of_centeredSum (S : CompactSVD M r) {p c : ℝ} (hp : 0 < p)
    (Ω : Sample n₁ n₂) (h : OperatorNormLE (centeredSum S p Ω) c) (Z : Mat n₁ n₂) :
    frobeniusNorm (tangentError S p Ω (tangentProj S Z)) ≤ c * frobeniusNorm Z := by
  have hZ := h.2 (entryVector Z)
  change (∑ a, ((centeredSum S p Ω *ᵥ entryVector Z) a)^2) ≤ c^2 * ∑ a, entryVector Z a ^ 2 at hZ
  rw [centeredSum_mulVec S hp, entryVector_energy, entryVector_energy, ← mul_pow] at hZ
  exact le_of_sq_le_sq hZ (mul_nonneg h.1 (Real.sqrt_nonneg _))

end
end MatrixCompletion.LocalIsometryProof

/-! # Bounding operator norm by Frobenius energy -/

namespace MatrixCompletion.Online.Fluctuations
open scoped BigOperators
noncomputable section

theorem operatorNormLE_of_energy {d₁ d₂ : ℕ} {A : Mat d₁ d₂} {t : ℝ} (ht : 0 ≤ t)
    (h : frobeniusNorm A^2 ≤ t^2) : OperatorNormLE A t := by
  refine ⟨ht, fun x => (Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x).trans ?_⟩
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [frobeniusNorm_sq] at h; simpa [frobeniusInner, sq] using h

end
end MatrixCompletion.Online.Fluctuations

namespace MatrixCompletion.Online
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

theorem operatorNormLE_iff_l2_norm (A : Mat n₁ n₂) (t : ℝ) :
    OperatorNormLE A t ↔ ‖A‖ ≤ t := by
  constructor
  · rintro ⟨ht, h⟩
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ht fun x =>
      le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h x
  · intro h
    refine ⟨(norm_nonneg A).trans h, fun x => ?_⟩
    have hb := (Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv (Fin n₂) ℝ).symm x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hb 2

def frameLeverage {n k : ℕ} (U : Mat n k) (i : Fin n) : ℝ := ∑ j, (U i j)^2

def prefixDraw (p : ℝ) (Ω : Sample n₁ n₂) (e : Entry n₁ n₂) : ℝ :=
  ((if e ∈ Ω then 1 else 0 : ℝ) - p) / p

end
end MatrixCompletion.Online
