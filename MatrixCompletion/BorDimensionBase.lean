import MatrixCompletion.Foundations

/-! # The tangent space to the manifold of orthogonal projections -/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Finset Classical Matrix Module
variable {ι : Type} [Fintype ι]

/-- Linearization of symmetry and the idempotence equation. -/
def tangent (P : Matrix ι ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {Q | Q.transpose = Q ∧ P*Q + Q*P = Q}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨asym,ha⟩ ⟨bsym,hb⟩
    refine ⟨by rw [transpose_add,asym,bsym],?_⟩
    rw [mul_add, add_mul, add_add_add_comm, ha, hb]
  smul_mem' := by
    rintro c A ⟨asym,ha⟩
    exact ⟨by rw [transpose_smul,asym], by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,ha]⟩

/-- A cut of the coordinate labels with no edge across it. -/
def separated (P : Matrix ι ι ℝ) (s : ι → Prop) : Prop :=
  ∀ i j, P i j ≠ 0 → (s i ↔ s j)

/-- Constrain the diagonal, and zero the cross terms between distinct
connected components. A set is a union of components precisely when no
nonzero entry joins it to its complement. -/
def constrained (P : Matrix ι ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {Q | Q ∈ tangent P ∧ (∀ i, Q i i = 0) ∧
    ∀ s, separated P s → separated Q s}
  zero_mem' := ⟨(tangent P).zero_mem,fun _ => rfl,fun _ _ _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro A B ⟨ha,da,sa⟩ ⟨hb,db,sb⟩
    refine ⟨(tangent P).add_mem ha hb, fun i => by rw [add_apply,da,db,add_zero], ?_⟩
    intro s hs i j h
    by_cases nz : A i j ≠ 0
    · exact sa s hs i j nz
    exact sb s hs i j (by simpa [not_not.mp nz] using h)
  smul_mem' := by
    rintro c A ⟨ha,da,sa⟩
    refine ⟨(tangent P).smul_mem c ha, fun i => by rw [smul_apply,da,smul_zero], ?_⟩
    intro s hs i j h
    exact sa s hs i j fun e => h (by rw [smul_apply,e,smul_zero])

/-- The dimension contribution of a side with fixed projection diagonal. -/
def g (n r : ℕ) : ℕ := (r-1)*(n-r-1)

theorem rank_trace (P : Matrix ι ι ℝ) (idemp : P*P = P) :
    (P.rank : ℝ) = P.trace := by
  have proj : LinearMap.IsProj (LinearMap.range (toLin' P)) (toLin' P) := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [toLin'_apply,toLin'_apply,mulVec_mulVec,idemp]
  have t := proj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι),LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin',toLin'_apply'] at t
  exact t.symm

private theorem sandwich {P Q : Matrix ι ι ℝ} (idemp : P*P=P)
    (eq : P*Q + Q*P = Q) : P*Q*P = 0 := by
  have h := congrArg (fun X : Matrix ι ι ℝ => X * P) eq
  simp only [add_mul,Matrix.mul_assoc Q P P,idemp] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Each projected direction maps the range to the kernel. -/
private def crossMap (P : Matrix ι ι ℝ) (idemp : P*P=P) :
    tangent P →ₗ[ℝ] (LinearMap.range P.mulVecLin →ₗ[ℝ] LinearMap.ker P.mulVecLin) where
  toFun Q := {
    toFun := fun x => ⟨Q.val.mulVecLin x.val,by
      obtain ⟨v,hv⟩ := x.property
      rw [LinearMap.mem_ker,← hv]
      simp only [mulVecLin_apply,mulVec_mulVec,← Matrix.mul_assoc,sandwich idemp Q.property.2,
        zero_mulVec]⟩
    map_add' := fun x y => Subtype.ext (map_add Q.val.mulVecLin x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul Q.val.mulVecLin c x.val) }
  map_add' := by
    intro Q R
    apply LinearMap.ext
    intro x
    exact Subtype.ext (add_mulVec Q.val R.val x.val)
  map_smul' := by
    intro c Q
    apply LinearMap.ext
    intro x
    exact Subtype.ext (smul_mulVec c Q.val x.val)

/-- A symmetric tangent is determined by its range-to-kernel block. -/
theorem tangent_dim (P : Matrix ι ι ℝ) (symm : P.transpose = P) (idemp : P*P=P) :
    finrank ℝ (tangent P) ≤ P.rank * (Fintype.card ι - P.rank) := by
  have inj : Function.Injective (crossMap P idemp) := by
    intro Q R eq
    have qp : Q.val * P = R.val * P := by
      apply Matrix.toLin'.injective
      rw [toLin'_mul,toLin'_mul]
      apply LinearMap.ext
      intro x
      let v : LinearMap.range P.mulVecLin := ⟨P.mulVecLin x, x,rfl⟩
      exact congrArg Subtype.val (LinearMap.congr_fun eq v)
    have pq := congrArg Matrix.transpose qp
    rw [transpose_mul,transpose_mul,Q.property.1,R.property.1,symm] at pq
    exact Subtype.ext (Q.property.2.symm.trans
      ((congrArg₂ (· + ·) pq qp).trans R.property.2))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_linearMap] at h
  have eq := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [finrank_pi] at eq
  rw [show finrank ℝ (LinearMap.ker P.mulVecLin) = Fintype.card ι - P.rank from
    by unfold Matrix.rank; omega] at h
  exact h

end
end MatrixCompletion.Nonadaptive.BorDimension
