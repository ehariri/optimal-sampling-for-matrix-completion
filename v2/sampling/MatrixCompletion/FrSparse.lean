import MatrixCompletion.FrSparseRigid
import MatrixCompletion.FrSparseThin

/-! # Existence and nonsingularity of sparse factor charts -/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Matrix Module Classical

variable {n m r : ℕ} {U : Mat n r} {X : Mat n m}

/-- Every orthonormal frame admits the sparse coordinates. -/
theorem sparse (U : Mat n r) (gram : U.transpose*U = 1) : Nonempty (Sparse U) := by
  obtain ⟨T,p,unit,h,least,one⟩ := normalized_minimal U gram
  have inj := change_inj gram T unit
  exact ⟨⟨U*T,T,unit,rfl,inj,p,least,one,fun j => h.size inj (least j).1,
    fun j => h.rigid inj (least j).1,h.thin⟩⟩

/-- The complementary factor of the sparse column basis has full row rank. -/
theorem Sparse.core (S : CompactSVD X r) (g : Sparse S.U) :
    ∃ Y : Mat r m, X = g.C*Y ∧ ∃ Z : Mat m r, Y*Z = 1 := by
  let D := diagonal S.σ
  have hD : IsUnit D.det := by
    rw [show D = diagonal S.σ from rfl,det_diagonal,isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun i _ => (S.positive i).ne'
  have hT := (isUnit_iff_isUnit_det _).mp g.unit
  refine ⟨g.T⁻¹ * D * S.V.transpose,?_,S.V * D⁻¹ * g.T,?_⟩
  · rw [g.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc S.U g.T g.T⁻¹,g.T.mul_nonsing_inv hT,Matrix.mul_one]
    exact S.reconstruct
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ S.V.transpose S.V,
      S.orthV,Matrix.mul_one,Matrix.mul_assoc g.T⁻¹ D D⁻¹,D.mul_nonsing_inv hD,
      Matrix.mul_one,g.T.nonsing_inv_mul hT]

/-- A chart perturbation vanishing at every observed coordinate of the
full matrix vanishes in parameter space. The fixed zeros and the pivots
rule out a nontrivial change of basis. -/
theorem Sparse.deriv (g : Sparse U) {Y J : Mat r m} {Z : Mat m r} {H : Mat n r}
    (hy : Y*Z = 1) (zero : H*Y + g.C*J = 0)
    (fixed : ∀ i j, i ∉ supp g.C j ∨ i = g.pivot j → H i j = 0) : H = 0 ∧ J = 0 := by
  have eq : H = g.C * (-(J*Z)) := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.neg_mul,← eq_neg_of_add_eq_zero_left zero,
      Matrix.mul_assoc,hy,Matrix.mul_one]
  have kill (j) : (-(J*Z)).col j = 0 := by
    apply g.rigid j
    · intro i hi
      change (g.C * (-(J*Z))) i j = 0
      rw [← eq]
      exact fixed _ _ (Or.inl hi)
    · change (g.C * (-(J*Z))) (g.pivot j) j = 0
      rw [← eq]
      exact fixed _ _ (Or.inr rfl)
  have hz : -(J*Z) = 0 := by ext i j; exact congrFun (kill j) i
  rw [hz,Matrix.mul_zero] at eq
  rw [eq,Matrix.zero_mul,zero_add] at zero
  refine ⟨eq,?_⟩
  ext i j
  have vanish : g.C *ᵥ J.col j = g.C *ᵥ 0 := by
    rw [mulVec_zero]
    change (g.C * J).col j = _
    rw [zero]
    rfl
  exact congrFun (g.inj vanish) i

end
end MatrixCompletion.Nonadaptive.FrSparse
