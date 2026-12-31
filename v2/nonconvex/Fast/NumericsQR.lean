import Fast.NumericsJacobi

/-!
# Thin bases and Gram inversion

These lemmas allow any thin orthonormalization of the computed columns,
including the case of zero columns. A two-block sketch uses one basis
for the joint column span. The same construction applies to each of the
two supports in the thresholded core.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n l r q k c : ℕ} {Y X C : Sq n} {A : Block n r} {B : Block n q}
    {ζ : ℝ}

/-- Algebraic result of a thin QR for an arbitrary column space. -/
structure Thin (V : Submodule ℝ (Row n)) where
  width : ℕ
  Q : Block n width
  iso : Ortho Q
  range : LinearMap.range Q.toLinearMap = V

namespace Thin
variable {V : Submodule ℝ (Row n)} (d : Thin V)

def basis (V : Submodule ℝ (Row n)) : Thin V := by
  let U := stdOrthonormalBasis ℝ V
  let Q := V.subtypeL.comp U.repr.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨Module.finrank ℝ V, Q, ?_, ?_⟩
  · intro x
    exact U.repr.symm.norm_map x
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (U.repr.symm z).property
    · intro hx
      refine ⟨U.repr ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (U.repr.symm_apply_apply ⟨x,hx⟩)

theorem width_eq : d.width = Module.finrank ℝ V := by
  have hi : Function.Injective d.Q.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change d.Q x = 0 at hx
    rw [← norm_eq_zero, ← d.iso, hx, norm_zero]
  have he := congrArg (fun U : Submodule ℝ (Row n) => Module.finrank ℝ U) d.range
  dsimp only at he
  refine Eq.trans ?_ he
  rw [LinearMap.finrank_range_of_inj hi]
  simp [Row, Fast.Transport.Vec]

theorem kill (ha : LinearMap.range A.toLinearMap ≤ V) : (off d.Q).comp A = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have h : A x ∈ LinearMap.range d.Q.toLinearMap :=
    d.range.symm ▸ ha ⟨x,rfl⟩
  obtain ⟨z, hz⟩ := h
  change d.Q z = A x at hz
  rw [comp_apply, ← hz, ← comp_apply, d.iso.exact, zero_apply, zero_apply]

def projection : Projection (onto d.Q) :=
  ⟨onto_adjoint _, d.iso.proj, d.iso.compl⟩

theorem support (g : Screen C q ζ)
    (hv : V = LinearMap.range (C.comp g.Q).toLinearMap) : g.Support d.Q := by
  refine ⟨d.iso, ?_, d.kill hv.ge⟩
  intro x
  have he : d.Q x ∈ LinearMap.range (C.comp g.Q).toLinearMap := by
    exact (show LinearMap.range d.Q.toLinearMap ≤ LinearMap.range (C.comp g.Q).toLinearMap
      from (d.range.trans hv).le) ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz.symm⟩

end Thin

def joint (A : Block n r) (B : Block n q) :=
  LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap

theorem joint_width (d : Thin (joint A B)) : d.width ≤ r+q := by
  rw [d.width_eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)
  have hA : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ r := by
    simpa [Row,Fast.Transport.Vec] using A.toLinearMap.finrank_range_le
  have hB : Module.finrank ℝ (LinearMap.range B.toLinearMap) ≤ q := by
    simpa [Row,Fast.Transport.Vec] using B.toLinearMap.finrank_range_le
  unfold joint
  omega

def powered (Y : Sq n) (c : ℕ) (A : Block n r) :=
  (Power.sketch Y (Y†) (100*c)).comp A

def Sketch.of_thin {g : Gaussian.Draw n r} {W : Block n l}
    (b : Band Y r) (hb : ∀ x, ‖b.rest‖ * ‖x‖ ≤ ‖b.S x‖)
    (hw : Ortho W) (hx : X.comp (off W) = 0)
    (d : Thin (joint (powered Y c (Gaussian.block g)) (powered Y c W))) :
    Sketch Y X (onto d.Q) c g :=
  ⟨b,hb,l,W,hw,hx,d.kill le_sup_left,d.kill le_sup_right⟩

theorem inverse_exists (C : Sq n) :
    ∃ B : Sq n, B + (C†).comp (C.comp B) = ContinuousLinearMap.id ℝ (Row n) := by
  let T := ContinuousLinearMap.id ℝ (Row n) + (C†).comp C
  have h : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change x + (C†) (C x) = 0 at hx
    have he := congrArg (fun z : Row n => ⟪z,x⟫) hx
    dsimp only at he
    rw [inner_add_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, inner_zero_left] at he
    exact norm_eq_zero.mp (by nlinarith only [he, sq_nonneg ‖C x‖])
  let e := LinearEquiv.ofBijective T.toLinearMap
    ⟨h, LinearMap.surjective_of_injective h⟩
  exact ⟨e.symm.toLinearMap.toContinuousLinearMap, ContinuousLinearMap.ext e.apply_symm_apply⟩

end Fast.Numerics
