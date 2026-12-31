import Fast.NumericsQR
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Ordered thin Gram--Schmidt

Process the columns in order, discard precisely zero residuals and
normalize the rest. The output is a thin frame even in the presence
of dependencies or an empty column list. The resulting projection is
independent of the particular thin basis.
-/

open scoped RealInnerProductSpace InnerProduct Classical
open ContinuousLinearMap Fast.Recovery Finset InnerProductSpace
noncomputable section
namespace Fast.Numerics.Thin

variable {n q r : ℕ} {V : Submodule ℝ (Row n)}

theorem onto_eq (d e : Thin V) : onto d.Q = onto e.Q := by
  have aux (a b : Thin V) : (onto a.Q).comp (onto b.Q) = onto b.Q := by
    have he := a.kill (A := b.Q) b.range.le
    rw [off,sub_comp,id_comp,sub_eq_zero] at he
    change (onto a.Q).comp (b.Q.comp (b.Q†)) = _
    rw [← comp_assoc,← he]
    rfl
  have h := congrArg (fun A : Sq n => A†) (aux e d)
  dsimp only at h
  rw [adjoint_comp,onto_adjoint,onto_adjoint,aux] at h
  exact h.symm

def keep (v : Fin q → Row n) : Finset (Fin q) :=
  univ.filter fun i => gramSchmidtNormed ℝ v i ≠ 0

def retained (v : Fin q → Row n) : Fin (keep v).card → Row n :=
  gramSchmidtNormed ℝ v ∘ (keep v).orderEmbOfFin rfl

theorem retained_orthonormal (v : Fin q → Row n) :
    Orthonormal ℝ (retained v) := by
  let f : Fin (keep v).card → {i | gramSchmidtNormed ℝ v i ≠ 0} :=
    fun i => ⟨(keep v).orderEmbOfFin rfl i,(mem_filter.mp
      ((keep v).orderEmbOfFin_mem rfl i)).2⟩
  have hi : Function.Injective f := fun _ _ h =>
    ((keep v).orderEmbOfFin rfl).injective (show (f _).val = (f _).val from congrArg Subtype.val h)
  exact (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v).comp f hi

theorem retained_span (v : Fin q → Row n) :
    Submodule.span ℝ (Set.range (retained v)) = Submodule.span ℝ (Set.range v) := by
  rw [← span_gramSchmidt ℝ v,← span_gramSchmidtNormed_range (𝕜 := ℝ) v,retained,
    Set.range_comp,range_orderEmbOfFin]
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range ..))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : gramSchmidtNormed ℝ v i = 0
  · rw [h]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def liftOrtho (v : Fin q → Row n) (h : Orthonormal ℝ v) :
    Thin (Submodule.span ℝ (Set.range v)) := by
  let P := Submodule.span ℝ (Set.range v)
  let a := Module.Basis.span h.linearIndependent
  have ha : Orthonormal ℝ a := by
    convert orthonormal_span h using 1
    funext i
    exact Subtype.ext (Module.Basis.span_apply h.linearIndependent i)
  let b : OrthonormalBasis (Fin q) ℝ P := OrthonormalBasis.mk ha a.span_eq.ge
  let Q := P.subtypeL.comp b.repr.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨q,Q,fun x => b.repr.symm.norm_map x,?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (b.repr.symm z).property
  · intro hx
    exact ⟨b.repr ⟨x,hx⟩,congrArg Subtype.val (b.repr.symm_apply_apply ⟨x,hx⟩)⟩

def ofColumns (v : Fin q → Row n) (hv : Submodule.span ℝ (Set.range v) = V) : Thin V :=
  ((retained_span v).trans hv) ▸ liftOrtho _ (retained_orthonormal v)

def cols (T : Block n q) (i : Fin q) := T (EuclideanSpace.single i 1)

theorem span_cols (T : Block n q) :
    Submodule.span ℝ (Set.range (cols T)) = LinearMap.range T.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin q) ℝ
  rw [LinearMap.range_eq_map,← b.toBasis.span_eq,Submodule.map_span,← Set.range_comp]
  simp [b,Function.comp_def]
  rfl

def qr (T : Block n q) : Thin (LinearMap.range T.toLinearMap) :=
  ofColumns (cols T) (span_cols T)

theorem span_pair (T : Block n q) (S : Block n r) :
    Submodule.span ℝ (Set.range (Fin.append (cols T) (cols S))) = joint T S := by
  have hr : Set.range (Fin.append (cols T) (cols S)) =
      Set.range (cols T) ∪ Set.range (cols S) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact .inl ⟨i,(Fin.append_left ..).symm⟩
      | right i => exact .inr ⟨i,(Fin.append_right ..).symm⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Fin.castAdd _ i,Fin.append_left ..⟩
      · exact ⟨Fin.natAdd _ i,Fin.append_right ..⟩
  rw [hr,Submodule.span_union,span_cols,span_cols,joint]

def qrJoint (T : Block n q) (S : Block n r) : Thin (joint T S) :=
  ofColumns (Fin.append (cols T) (cols S)) (span_pair T S)

end Fast.Numerics.Thin

