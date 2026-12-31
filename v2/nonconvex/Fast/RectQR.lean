import Fast.RectQRBlock

/-!
# Ordered thin QR commutes with an isometric embedding

An entire QR result is compared as a dependent pair consisting of its
width and its column map. In particular the same indices are retained
even in the presence of zero or linearly dependent input columns.
-/

open scoped RealInnerProductSpace InnerProduct Classical
open ContinuousLinearMap Fast.Recovery Fast.Numerics InnerProductSpace
noncomputable section
namespace Fast.RectQR

variable {m N q r : ℕ} {E : Block N m}

theorem gs_map (he : Ortho E) (w : Fin q → Row m) (j : Fin q) :
    gramSchmidt ℝ (E ∘ w) j = E (gramSchmidt ℝ w j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gramSchmidt_def, gramSchmidt_def ℝ w, map_sub, map_sum, Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_Iio.mp hi), Submodule.starProjection_singleton,
      Submodule.starProjection_singleton, he.inner, he, map_smul]

theorem normed_map (he : Ortho E) (w : Fin q → Row m) :
    gramSchmidtNormed ℝ (E ∘ w) = E ∘ gramSchmidtNormed ℝ w := by
  funext j
  rw [Function.comp_apply, gramSchmidtNormed, gramSchmidtNormed, gs_map he, he, map_smul]

theorem keep_map (he : Ortho E) (w : Fin q → Row m) : Thin.keep (E ∘ w) = Thin.keep w := by
  have hinj : ∀ x, E x = 0 ↔ x = 0 := by
    intro x
    rw [← norm_eq_zero, he, norm_eq_zero]
  simp only [Thin.keep, normed_map he w, Function.comp_apply, Ne, hinj]

abbrev Cols (N : ℕ) := Σ r, Fin r → Row N
abbrev Factor (N : ℕ) := Σ r, Block N r

def columns (A : Block N q) : Cols N := ⟨q,Thin.cols A⟩
def factor (A : Block N q) : Factor N := ⟨q,A⟩
def liftCols (E : Block N m) (z : Cols m) : Cols N := ⟨z.1,E ∘ z.2⟩
def liftFactor (E : Block N m) (z : Factor m) : Factor N := ⟨z.1,E.comp z.2⟩

theorem retained_map (he : Ortho E) (w : Fin q → Row m) :
    (⟨_, Thin.retained (E ∘ w)⟩ : Cols N) = liftCols E ⟨_,Thin.retained w⟩ := by
  let select (S : Finset (Fin q)) (z : Fin q → Row N) : Cols N :=
    ⟨S.card, z ∘ S.orderEmbOfFin rfl⟩
  change select (Thin.keep (E ∘ w)) (gramSchmidtNormed ℝ (E ∘ w)) = _
  rw [keep_map he, normed_map he]
  rfl

theorem liftOrtho_cols (v : Fin q → Row N) (hv : Orthonormal ℝ v) :
    columns (Thin.liftOrtho v hv).Q = ⟨q,v⟩ := by
  change (⟨q, Thin.cols (Thin.liftOrtho v hv).Q⟩ : Cols N) = ⟨q,v⟩
  congr 1
  funext i
  unfold Thin.cols Thin.liftOrtho
  dsimp only
  rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, OrthonormalBasis.repr_symm_single,
    OrthonormalBasis.coe_mk]
  exact Module.Basis.span_apply hv.linearIndependent i

private theorem cast_cols {S T : Submodule ℝ (Row N)} (d : Thin S) (h : S = T) :
    columns ((h ▸ d : Thin T).Q) = columns d.Q := by
  subst T
  rfl

theorem ofColumns_cols (v : Fin q → Row N) {S : Submodule ℝ (Row N)}
    (hv : Submodule.span ℝ (Set.range v) = S) :
    columns (Thin.ofColumns v hv).Q = ⟨_,Thin.retained v⟩ := by
  rw [Thin.ofColumns, cast_cols, liftOrtho_cols]

theorem factor_of_columns {A : Block N q} {B : Block N r}
    (h : columns A = columns B) : factor A = factor B := by
  have hh : q = r := congrArg Sigma.fst h
  subst r
  have he : Thin.cols A = Thin.cols B := eq_of_heq (Sigma.mk.inj h).2
  have hAB : A = B := by
    apply ContinuousLinearMap.ext
    intro x
    let b := EuclideanSpace.basisFun (Fin q) ℝ
    rw [← b.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, EuclideanSpace.basisFun_apply]
    exact congrArg (_ • ·) (congrFun he i)
  rw [hAB]

theorem qr_map (he : Ortho E) (A : Block m q) :
    factor (Thin.qr (E.comp A)).Q = factor (E.comp (Thin.qr A).Q) := by
  refine factor_of_columns ?_
  have hc : Thin.cols (E.comp A) = E ∘ Thin.cols A := rfl
  change columns (Thin.qr (E.comp A)).Q = liftCols E (columns (Thin.qr A).Q)
  rw [Thin.qr, Thin.qr, ofColumns_cols, ofColumns_cols, hc]
  exact retained_map he _

theorem qrJoint_map (he : Ortho E) (A : Block m q) (B : Block m r) :
    factor (Thin.qrJoint (E.comp A) (E.comp B)).Q = factor (E.comp (Thin.qrJoint A B).Q) := by
  refine factor_of_columns ?_
  have hc : Fin.append (Thin.cols (E.comp A)) (Thin.cols (E.comp B)) =
      E ∘ Fin.append (Thin.cols A) (Thin.cols B) := by
    funext i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left, Function.comp_apply, Fin.append_left]; rfl
    | right i => rw [Fin.append_right, Function.comp_apply, Fin.append_right]; rfl
  change columns (Thin.qrJoint (E.comp A) (E.comp B)).Q =
    liftCols E (columns (Thin.qrJoint A B).Q)
  rw [Thin.qrJoint, Thin.qrJoint, ofColumns_cols, ofColumns_cols, hc]
  exact retained_map he _

theorem qr_restrict {u : Fin m ↪ Fin N} {A : Block N q} (ha : Rows u A) :
    factor (Thin.qr A).Q =
      factor ((Rect.embed u).comp (Thin.qr (((Rect.embed u)†).comp A)).Q) := by
  have h := qr_map (Rect.embed_ortho u) (((Rect.embed u)†).comp A)
  rw [Rect.reconstruct_rows u ha] at h
  exact h

theorem qrJoint_restrict {u : Fin m ↪ Fin N} {A : Block N q} {B : Block N r}
    (ha : Rows u A) (hb : Rows u B) :
    factor (Thin.qrJoint A B).Q =
      factor ((Rect.embed u).comp (Thin.qrJoint (((Rect.embed u)†).comp A)
        (((Rect.embed u)†).comp B)).Q) := by
  have h := qrJoint_map (Rect.embed_ortho u) (((Rect.embed u)†).comp A)
    (((Rect.embed u)†).comp B)
  rw [Rect.reconstruct_rows u ha, Rect.reconstruct_rows u hb] at h
  exact h

end Fast.RectQR
