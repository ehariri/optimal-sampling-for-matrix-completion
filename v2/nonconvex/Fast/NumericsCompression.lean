import Fast.NumericsProcedure
import Fast.TrajectoryData
import Fast.ComputeGram

/-!
# Matrix-free identities for the spectral update

The ambient operators in the error proof have small representations.
An input product uses the two stored factors and a sparse residual.
The projected product uses two thin bases, each of width at most 2r.
Inverting the Gram operators on these bases gives exactly the padded
inverses. Identity padding never contributes a selected column or a
summand of the damped scalar product.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n r k l q c : ℕ} {ζ : ℝ} {Y C : Sq n} {U : Block n l} {V : Block n q}

theorem State.input_product (s : State n r) (Ω : Finset (Entry n)) (p : ℝ)
    (B : Mat n) (W : Block n k) :
    (action (correction Ω p (observe Ω B) s.X)).comp W =
      (Trajectory.leftFactor s).comp ((s.W†).comp W) +
      (1 / p) • (action (Trajectory.sparse Ω B s)).comp W := by
  rw [← Trajectory.corrected_eq, Trajectory.corrected, add_comp, comp_assoc, smul_comp]

theorem State.transpose_product (s : State n r) (Ω : Finset (Entry n)) (p : ℝ)
    (B : Mat n) (W : Block n k) :
    ((action (correction Ω p (observe Ω B) s.X))†).comp W =
      s.W.comp (((Trajectory.leftFactor s)†).comp W) +
      (1 / p) • ((action (Trajectory.sparse Ω B s))†).comp W := by
  rw [← Trajectory.corrected_eq, Trajectory.corrected, map_add, map_smulₛₗ,
    conj_trivial, adjoint_comp, adjoint_adjoint, add_comp, comp_assoc, smul_comp]

namespace Compression

def lift (U : Block n l) (V : Block n q) (D : Block l q) :=
  U.comp (D.comp (V†))

def pad (V : Block n q) (B : Sq q) := off V + lift V V B

def core (U : Block n l) (Y : Sq n) (V : Block n q) := (U†).comp (Y.comp V)

def basis (U : Block n l) (Y : Sq n) :=
  Thin.basis (LinearMap.range ((Y†).comp U).toLinearMap)

theorem basis_width (U : Block n l) (Y : Sq n) : (basis U Y).width ≤ l := by
  rw [basis, Thin.width_eq]
  simpa [Row,Fast.Transport.Vec] using ((Y†).comp U).toLinearMap.finrank_range_le

theorem projection (U : Block n l) (Y : Sq n) :
    (onto U).comp Y = lift U (basis U Y).Q (core U Y (basis U Y).Q) := by
  have h := (basis U Y).kill (A := (Y†).comp U) le_rfl
  have he := congrArg (fun T : Block n l => T†) h
  simp only [adjoint_comp, adjoint_adjoint, off_adjoint, map_zero] at he
  rw [off, comp_sub, comp_id, sub_eq_zero] at he
  rw [onto, comp_assoc, he]
  simp only [lift, core, onto, comp_assoc]

theorem lift_adjoint (U : Block n l) (V : Block n q) (D : Block l q) :
    (lift U V D)† = lift V U (D†) := by
  rw [lift, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc, lift]

theorem compose {W : Block n k} (hv : Ortho V) (D : Block l q) (B : Block q k) :
    (lift U V D).comp (lift V W B) = lift U W (D.comp B) := by
  simp only [lift, comp_assoc]
  rw [← comp_assoc (V†) V, hv.gram, id_comp]

theorem times_pad (hv : Ortho V) (D : Block l q) (B : Sq q) :
    (lift U V D).comp (pad V B) = lift U V (D.comp B) := by
  have hz : (V†).comp (off V) = 0 := by
    simpa only [adjoint_comp, off_adjoint, map_zero] using
      congrArg (fun L : Block n q => L†) hv.exact
  rw [pad, comp_add, compose hv]
  conv_lhs => lhs; unfold lift; rw [comp_assoc, comp_assoc, hz, comp_zero, comp_zero]
  rw [zero_add]

theorem padded_inverse (hu : Ortho U) (hv : Ortho V) {D : Block l q} {B : Sq q}
    (h : B + (D†).comp (D.comp B) = ContinuousLinearMap.id ℝ (Row q)) :
    pad V B + ((lift U V D)†).comp ((lift U V D).comp (pad V B)) =
      ContinuousLinearMap.id ℝ (Row n) := by
  rw [times_pad hv, lift_adjoint, compose hu, pad, add_assoc]
  have he : lift V V B + lift V V ((D†).comp (D.comp B)) = onto V := by
    rw [lift, lift, ← comp_add, ← add_comp, h, id_comp, onto]
  rw [he, off, sub_add_cancel]

end Compression

theorem Jacobi.unique (j : Jacobi C ζ) {B : Sq n}
    (hb : B + (C†).comp (C.comp B) = ContinuousLinearMap.id ℝ (Row n)) : j.B = B := by
  let T := ContinuousLinearMap.id ℝ (Row n) + (C†).comp C
  have he : T.comp B = ContinuousLinearMap.id ℝ (Row n) := by
    rw [show T = _ from rfl, add_comp, id_comp, comp_assoc, hb]
  have ht : Function.Surjective T.toLinearMap :=
    fun x => ⟨B x, show (T.comp B) x = x by rw [he, id_apply]⟩
  have hi : Function.Injective T.toLinearMap := LinearMap.injective_iff_surjective.mpr ht
  apply ContinuousLinearMap.ext
  intro x
  apply hi
  change j.B x + (C†) (C (j.B x)) = (T.comp B) x
  rw [j.equation, he, id_apply]

theorem Jacobi.padded (j : Jacobi C ζ) (hu : Ortho U) (hv : Ortho V)
    {D : Block l q} (hc : C = Compression.lift U V D)
    {B : Sq q} (hb : B + (D†).comp (D.comp B) = ContinuousLinearMap.id ℝ (Row q)) :
    j.B = Compression.pad V B := by
  apply j.unique
  rw [hc]
  exact Compression.padded_inverse hu hv hb

theorem Jacobi.small_inverse (j : Jacobi C ζ) (hu : Ortho U) (hv : Ortho V)
    {D : Block l q} (hc : C = Compression.lift U V D) :
    j.B = Compression.pad V (Pivot.smallInverse D) :=
  j.padded hu hv hc (ContinuousLinearMap.ext (Pivot.small_equation D))

theorem Jacobi.null (j : Jacobi C ζ) {x : Row n} (hx : j.B x = x) : C x = 0 := by
  have he := j.equation x
  rw [hx, add_eq_left] at he
  have hi := congrArg (fun z : Row n => ⟪z,x⟫) he
  dsimp only at hi
  rw [adjoint_inner_left, real_inner_self_eq_norm_sq, inner_zero_left] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

theorem Jacobi.kept_subset (j : Jacobi C ζ) {A : Finset (Fin n)}
    (hp : Pivot.Padded j.B A j.V) : j.kept ⊆ A := by
  intro i hi
  by_contra hx
  have he := (Finset.mem_filter.mp hi).2
  rw [Jacobi.d, hp i hx, real_inner_self_eq_norm_sq, j.V.norm_eq_one] at he
  norm_num at he

/-- Padding contributes no term to the multiplier after damping. Only
the active vectors in the small Jacobi array are needed. -/
theorem Jacobi.active_product (j : Jacobi C (1/(n:ℝ)^100)) {A : Finset (Fin n)}
    (hp : Pivot.Padded j.B A j.V) (c : ℕ) (x : Row n) :
    C (j.B (j.multiplier c x)) =
      ∑ i ∈ A, (Gevrey.approxCore c (j.d i) * ⟪j.V i,x⟫) • C (j.B (j.V i)) := by
  rw [← j.V.sum_repr (j.multiplier c x), map_sum, map_sum]
  simp_rw [multiplier, basisOp_coord, map_smul, Function.comp_apply, j.V.repr_apply_apply]
  refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
  intro i _ hi
  rw [hp i hi, j.null (hp i hi), smul_zero]

namespace Computation
variable {g : Gaussian.Draw n r} {s : State n r} (u : Computation s Y c g)

theorem input_factorization : ∃ (l q : ℕ) (U : Block n l) (V : Block n q) (D : Block l q),
    Ortho U ∧ Ortho V ∧ q ≤ l ∧ l ≤ 2*r ∧ u.C = Compression.lift U V D := by
  let d := Compression.basis u.basis.Q Y
  exact ⟨u.basis.width,d.width,u.basis.Q,d.Q,Compression.core u.basis.Q Y d.Q,
    u.basis.iso,d.iso,Compression.basis_width _ _,sketch_width u.basis,
    Compression.projection _ _⟩

/-- Both inverse Gram computations on the same small rectangular core.
No matrix inverse of order n is necessary. -/
theorem compressed_inverses (h : Setup n r c) :
    ∃ (l q : ℕ) (U : Block n l) (V : Block n q) (D : Block l q),
      Ortho U ∧ Ortho V ∧ q ≤ l ∧ l ≤ 2*r ∧ u.C = Compression.lift U V D ∧
      u.right.B = Compression.pad V (Pivot.smallInverse D) ∧
      u.left.B = Compression.pad U (Pivot.smallInverse (D†)) := by
  obtain ⟨l,q,U,V,D,hu,hv,hq,hl,he⟩ := u.input_factorization
  refine ⟨l,q,U,V,D,hu,hv,hq,hl,he,(u.jr h).small_inverse hu hv he,?_⟩
  have ht : u.C† = Compression.lift V U (D†) := by rw [he, Compression.lift_adjoint]
  exact (u.jl h).small_inverse hv hu ht

theorem retained_widths (h : Setup n r c) :
    (u.jr h).kept.card ≤ 2*r ∧ (u.jl h).kept.card ≤ 2*r := by
  have hp : 1 ≤ 2*r := by have := h.positive; omega
  have h₁ := (u.right.decay hp _ le_rfl).1
  have h₂ := (u.left.decay hp _ le_rfl).1
  exact ⟨(Finset.card_le_card ((u.jr h).kept_subset h₁)).trans u.right.size,
    (Finset.card_le_card ((u.jl h).kept_subset h₂)).trans u.left.size⟩

theorem raw_product (h : Setup n r c) (x : Row n) :
    u.raw h x = u.C x - ∑ i ∈ u.right.A,
      (Gevrey.approxCore c ((u.jr h).d i) * ⟪(u.jr h).V i,x⟫) •
        u.C (u.right.B ((u.jr h).V i)) := by
  have hp : 1 ≤ 2*r := by have := h.positive; omega
  have he := (u.jr h).active_product (u.right.decay hp _ le_rfl).1 c x
  exact congrArg (fun z => u.C x - z) he

private theorem projection_pair {L : Block n l} {R : Block n q} (Z : Sq n) :
    (onto L).comp (Z.comp (onto R)) =
      Compression.lift L R (Compression.core L Z R) := by
  simp only [onto, Compression.lift, Compression.core, comp_assoc]

theorem output_factorization (h : Setup n r c) :
    u.out h = Compression.lift (u.leftBasis h).Q (u.rightBasis h).Q
      (Compression.core (u.leftBasis h).Q (u.raw h) (u.rightBasis h).Q) :=
  projection_pair _

end Computation
end Fast.Numerics
