import MatrixCompletion.FrSparsePoly
import MatrixCompletion.FrSparseBase

/-! # Regularity and support restrictions of sparse charts -/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Classical Leverage Module SampleReuse Matrix
variable {n m r : ℕ} {X : Mat n m} {Y : Mat r m} {U : Mat n r}
  {Ω : Sample n m}

theorem satisfies (g : Sparse U) (Y : Mat r m) (Ω : Sample n m) :
    (poly (supp g.C) Ω).system (pair g.C Y) =
      (poly (supp g.C) Ω).data (sampleProj Ω (g.C*Y)) := by
  funext e
  rcases e with ⟨i,j⟩ | e
  · simp only [poly,eqns,rhs,Sum.elim_inl]
    by_cases h : IsLeast (↑(supp g.C j) : Set (Fin n)) i
    · rw [if_pos h,if_pos (Or.inr h)]
      change g.C i j = 1
      rw [h.unique (g.first j),g.one]
    rw [if_neg h]
    split
    · next h' =>
      change g.C i j = 0
      simpa [supp] using h'.resolve_right h
    rfl
  rfl

open private BorCoord.Along BorCoord.Along.mul BorCoord.Along.observed
  from MatrixCompletion.BorEnumKer in
theorem kernel (g : Sparse U) {x h : Ix n m r → ℝ}
    (zero : fderiv ℝ (poly (supp g.C) Ω).system x h = 0) :
    (∀ i j, i ∉ supp g.C j ∨ i = g.pivot j → left h i j = 0) ∧
    sampleProj Ω (left h * right x + left x * right h) = 0 := by
  let line := fun t : ℝ => x + t • h
  have origin : line 0 = x := by simp [line]
  have tangent : HasDerivAt line h 0 := by
    simpa only [line,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x)
  have hd := ((poly (supp g.C) Ω).smooth.hasStrictFDerivAt (x:=line 0) le_rfl).hasFDerivAt
  have chain := hd.comp_hasDerivAt 0 tangent
  rw [origin,zero] at chain
  have van (e) := hasDerivAt_pi.mp chain e
  have entry := hasDerivAt_pi.mp tangent
  have l : BorCoord.Along (fun t => left (line t)) (left h) := fun i j => entry (.inl (i,j))
  have u : BorCoord.Along (fun t => right (line t)) (right h) := fun i j => entry (.inr (i,j))
  have obs := BorCoord.Along.observed (BorCoord.Along.mul l u) Ω
  simp only [origin] at obs
  refine ⟨?_,Matrix.ext fun i j => (obs i j).unique (van (.inr (i,j)))⟩
  intro i j h'
  have test : i ∉ supp g.C j ∨ IsLeast (↑(supp g.C j) : Set (Fin n)) i :=
    h'.imp_right (fun e : i = g.pivot j => by rw [e]; exact g.first j)
  have v := van (.inl (i,j))
  simp only [Function.comp_apply,poly,eqns,Sum.elim_inl,if_pos test,Pi.zero_apply] at v
  exact (l i j).unique v

def motions (g : Sparse U) (Y : Mat r m) : Submodule ℝ (Mat n m) where
  carrier := {Z | ∃ (D : Mat n r) (E : Mat r m), Z = D*Y + g.C*E ∧
    (∀ i j, g.C i j = 0 → D i j = 0) ∧ (∀ j, D (g.pivot j) j = 0)}
  zero_mem' := ⟨0,0,by simp,fun _ _ _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨D,E,rfl,h,p⟩ ⟨D',E',rfl,h',p'⟩
    exact ⟨D+D',E+E',by simp [Matrix.add_mul,Matrix.mul_add]; abel,
      fun i j z => by simp [h i j z,h' i j z], fun j => by simp [p j,p' j]⟩
  smul_mem' := by
    rintro c _ ⟨D,E,rfl,h,p⟩
    exact ⟨c • D,c • E,by simp [Matrix.smul_mul,Matrix.mul_smul,smul_add],
      fun i j z => by simp [h i j z], fun j => by simp [p j]⟩

theorem motions_le (S : CompactSVD X r) (g : Sparse S.U) (eq : X = g.C*Y) :
    motions g Y ≤ tangentSpace S := by
  have leftZero : (1-S.U*S.U.transpose)*g.C = 0 := by
    rw [g.eq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc S.U.transpose,
      S.orthU,Matrix.one_mul,sub_self]
  have rightZero : Y*(1-S.V*S.V.transpose) = 0 := by
    have unit := (Matrix.isUnit_iff_isUnit_det g.T).mp g.unit
    have yt : Y = g.T⁻¹ * (S.U.transpose * X) := by
      conv_rhs => arg 2; arg 2; rw [eq]
      rw [g.eq,← Matrix.mul_assoc S.U.transpose,← Matrix.mul_assoc S.U.transpose,S.orthU,
        Matrix.one_mul,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,Matrix.one_mul]
    have vr : S.V.transpose*(1-S.V*S.V.transpose) = 0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,S.orthV,Matrix.one_mul,sub_self]
    rw [yt]
    conv_lhs => arg 1; arg 2; arg 2; rw [S.reconstruct]
    simp only [Matrix.mul_assoc,vr,Matrix.mul_zero]
  rintro _ ⟨D,E,rfl,_,_⟩
  have van : (1-S.U*S.U.transpose)*(D*Y+g.C*E)*(1-S.V*S.V.transpose) = 0 := by
    simp only [Matrix.mul_add,← Matrix.mul_assoc,leftZero,Matrix.zero_mul,add_zero]
    rw [Matrix.mul_assoc,rightZero,Matrix.mul_zero]
  rw [← Recht.tangentPerp_factor] at van
  exact (sub_eq_zero.mp van).symm

end
end MatrixCompletion.Nonadaptive.FrSparse
