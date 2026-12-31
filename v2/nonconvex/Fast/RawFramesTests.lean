import Fast.RawFramesModel
import Fast.CoeffInputs

/-!
# Domination of the real frame tests by complex trace tests

Restricting to one side reduces the ordinary norm. In a weighted
test, pinning the opposite side selects exactly the requested row
or column of the original mask. The coordinate test pins the same
side as the restriction. The inequalities hold for every mask.
-/

open Fast.Numerics Fast.Isometry Fast.Oriented Fast.Expansion Fast.Coefficients
open Fast.Recovery (Row cols rows)
open Fast.Comparison (productTest)
open MatrixCompletion (CompactSVD)
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Fast.RawFrames
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {n r q : ℕ} {M : MatrixCompletion.Mat n n} {h p : ℝ}

/-- Product in order, including the zero-factor case. -/
theorem complexify_prod (L : List (Sq (2*n))) :
    complexify L.prod = (L.map complexify).prod := by
  induction L with
  | nil => simp
  | cons X L ih => rw [List.prod_cons,complexify_mul,ih,List.map_cons,List.prod_cons]

theorem packed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Row (2*n) →L[ℝ] F) (W : Block (2*n) (2*r))
    (v : Shape → Sq (2*n)) {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    Shape.test (productTest P W q) v (Shape.pack w) =
      P.comp ((List.ofFn fun i => v (w i)).prod.comp W) := by
  rw [Shape.test_pack _ _ hw]
  change P.comp ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ q (Sq (2*n))
    (fun i => v (w i))).comp W) = _
  rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply]

private theorem matrix_bound (X : Matrix (Label n) (Label r) ℂ) (z : Row (2*r)) :
    ‖X.toEuclideanLin (embed z)‖ ≤ ‖X‖ * ‖z‖ := by
  have h : ‖X.toEuclideanLin (embed z)‖ ≤ ‖X‖ * ‖embed z‖ :=
    Matrix.l2_opNorm_mulVec X (embed z)
  rwa [norm_embed] at h

theorem plain (P : Block n (2*n)) (hP : ‖P‖ ≤ 1) (X : Block (2*n) (2*r)) :
    ‖P.comp X‖ ≤ ‖complexify X‖ := by
  rw [norm_complexify]
  exact (ContinuousLinearMap.opNorm_comp_le P X).trans
    (mul_le_of_le_one_left (norm_nonneg _) hP)

theorem diag_action (D : Label n → ℂ) (X : Block (2*n) (2*r)) (z : Row (2*r)) (i : Label n) :
    (Matrix.diagonal D * complexify X).toEuclideanLin (embed z) i =
      D i * (X z (halves n i) : ℂ) := by
  have h₀ : (Matrix.diagonal D * complexify X).toEuclideanLin (embed z) =
      (Matrix.diagonal D).toEuclideanLin ((complexify X).toEuclideanLin (embed z)) := by
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  rw [h₀,apply_embed,Matrix.toEuclideanLin_apply]
  exact Matrix.mulVec_diagonal D (WithLp.ofLp (embed (X z))) i

theorem coordinate (P : Block n (2*n)) (i : Fin n) (o : Label n)
    (hP : ∀ x, P x i = x (halves n o)) (X : Block (2*n) (2*r)) (h : ℝ) :
    ‖((1/Real.sqrt h : ℝ) • ((coord i).comp P)).comp X‖ ≤
      ‖Expansion.pinned (complexify X) o‖ / Real.sqrt h := by
  have hb : ‖((coord i).comp P).comp X‖ ≤ ‖Expansion.pinned (complexify X) o‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have he := (PiLp.norm_apply_le ((Expansion.pinned (complexify X) o).toEuclideanLin (embed z)) o).trans
      (matrix_bound _ _)
    have hp : Expansion.pinned (complexify X) o =
        Matrix.diagonal (fun j => if j = o then (1:ℂ) else 0) * complexify X := by
      ext j k
      simp only [Expansion.pinned, Matrix.diagonal_mul]
      split_ifs <;> rfl
    have hd := diag_action (fun j => if j = o then (1:ℂ) else 0) X z o
    rw [← hp,if_pos rfl,one_mul] at hd
    have hh := congrArg norm hd
    rw [Complex.norm_real] at hh
    change ‖P (X z) i‖ ≤ _
    rw [hP]
    exact hh.ge.trans he
  rw [ContinuousLinearMap.smul_comp,norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / Real.sqrt h by positivity)).trans_eq (by ring)

theorem weighted (P : Block n (2*n)) (ι : Fin n → Label n) (hi : Function.Injective ι)
    (hP : ∀ x i, P x i = x (halves n (ι i))) (X : Block (2*n) (2*r))
    (ξ : Mask (Label n)) (o : Label n) (w : Fin n → ℝ)
    (hw : ∀ i, Real.sqrt (1+ξ.val o (ι i)) = w i) :
    ‖((Transport.weight w).comp P).comp X‖ ≤ ‖sampled (complexify X) ξ o‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  refine le_trans ?_ (matrix_bound (sampled (complexify X) ξ o) z)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image ι))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn]
  apply sum_le_sum
  intro i _
  have hs : sampled (complexify X) ξ o =
      Matrix.diagonal (fun j => (Real.sqrt (1+ξ.val o j) : ℂ)) * complexify X := by
    ext j k
    simp only [sampled, Matrix.diagonal_mul]
    rfl
  have hd := diag_action (fun j => (Real.sqrt (1+ξ.val o j) : ℂ)) X z (ι i)
  rw [← hs,hw,← Complex.ofReal_mul] at hd
  have he := congrArg norm hd
  rw [Complex.norm_real] at he
  simp only [ContinuousLinearMap.comp_apply, Transport.weight_apply,hP]
  exact pow_le_pow_left₀ (norm_nonneg _) he.ge 2

theorem column_weights (p : ℝ) (Ω : Finset (Entry n)) (j i : Fin n) :
    Real.sqrt (1 + (cross p Ω).val (.inr j) (.inl i)) = weights Ω p (i,j) := by
  simp only [cross,side,idx,Sum.elim_inl,Sum.elim_inr,id_eq,Bool.false_eq_true,
    if_false,MaskAverage.xi,weights]
  split_ifs <;> simp

theorem row_weights (p : ℝ) (Ω : Finset (Entry n)) (i j : Fin n) :
    Real.sqrt (1 + (cross p Ω).val (.inl i) (.inr j)) = weights Ω p (i,j) := by
  simp only [cross,side,idx,Sum.elim_inl,Sum.elim_inr,id_eq,Bool.true_eq_false,
    if_false,if_true,MaskAverage.xi,weights]
  split_ifs <;> simp

end Fast.RawFrames
