import Fast.RectCorePower

/-!
# Identical small active frames and damped products

We identify every chosen active column with its small counterpart,
including the exact column ordering. This identifies the two final QR
bases as well. The proof does not depend on the choice of orthogonal
completion used in the ambient analysis.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectQR
noncomputable section
namespace Fast.RectCore

variable {N m n q l b c t k : ℕ} {C : Sq N} {P : Block N l} {W : Block N q}
    {D : Block l q} {j : Jacobi C (1/(N:ℝ)^100)}

private theorem basis_factor {Q : Block N k} (V : ONB q) (J : Finset (Fin q))
    (h : J.card = k) (hc : ∀ i : Fin k,
      Q (EuclideanSpace.single i 1) = W (V (J.orderEmbOfFin h i))) :
    factor Q = factor (W.comp (basisPart V J)) := by
  subst k
  apply factor_of_columns
  unfold columns
  congr 1
  funext i
  rw [Thin.cols, Thin.cols, hc, comp_apply, RectPivot.basisPart_col]

structure Active (C : Sq N) (P : Block N l) (W : Block N q) (D : Block l q)
    (j : Jacobi C (1/(N:ℝ)^100)) (t : ℕ) : Prop where
  ortho : Ortho W
  forward : C.comp W = P.comp D
  supported : (off W).comp (C†) = 0
  intertwine : ∀ x, j.B (W x) = W (Pivot.smallInverse D x)
  width : q ≤ N
  aligned : RectPivot.Aligned width W j.V (RectPivot.small D t)
  pad : Pivot.Padded j.B (Pivot.active width) j.V

theorem trace_active (hu : Ortho P) (hw : Ortho W)
    (hs : (off W).comp (C†) = 0) (hd : C.comp W = P.comp D)
    (hq : q ≤ N) (hqb : q ≤ b) (hb : 1 ≤ b) (hn : 1 ≤ N) (hc : N ≤ 2^c) :
    Active C P W D ((Pivot.fromBlock C b c W hw hs hq hqb).jacobi hb hn hc)
      (Pivot.count b c) :=
  ⟨hw,hd,hs,inverse_intertwine hu hw hd,hq,
    RectPivot.trace_coordinates hu hw hs hd hq hqb c _,
    ((Pivot.fromBlock C b c W hw hs hq hqb).decay hb _ le_rfl).1⟩

namespace Active
variable (h : Active C P W D j t)
include h

theorem selected : factor j.screen.Q = factor (W.comp (activeFrame D t)) := by
  obtain ⟨he,hv⟩ := RectPivot.selected h.ortho h.intertwine h.aligned h.pad
  exact basis_factor _ _ he hv

theorem basis :
    factor (Thin.qr (C.comp j.screen.Q)).Q = factor (candidate P D t).Q := by
  let f (z : Factor N) := factor (Thin.qr (C.comp z.2)).Q
  have he := congrArg f h.selected
  change factor (Thin.qr (C.comp j.screen.Q)).Q =
    factor (Thin.qr (C.comp (W.comp (activeFrame D t)))).Q at he
  rw [← comp_assoc C, h.forward] at he
  exact he

theorem support :
    C = P.comp (D.comp (W†)) := by
  have he := congrArg (fun A : Sq N => A†) h.supported
  simp only [adjoint_comp, adjoint_adjoint, off_adjoint, map_zero] at he
  rw [off, comp_sub, comp_id, sub_eq_zero, onto, ← comp_assoc C, h.forward, comp_assoc] at he
  exact he

omit h in
theorem multiplier (D : Block l q) (t c : ℕ) (x : Row q) :
    smallRaw D t c x = D x - ∑ i,
      (Gevrey.approxCore c (RectPivot.diagonal D t i) * ⟪RectPivot.small D t i,x⟫) •
        D (Pivot.smallInverse D (RectPivot.small D t i)) := by
  let V := RectPivot.small D t
  let d := Gevrey.approxCore c ∘ RectPivot.diagonal D t
  change D x - D (Pivot.smallInverse D (basisOp V d x)) = _
  rw [← V.sum_repr (basisOp V d x), map_sum, map_sum]
  simp_rw [map_smul, basisOp_coord, V.repr_apply_apply]
  rfl

theorem raw (c : ℕ) :
    C - (C.comp j.B).comp (j.multiplier c) = liftedRaw P W D t c := by
  apply ContinuousLinearMap.ext
  intro x
  change C x - C (j.B (j.multiplier c x)) = P (smallRaw D t c ((W†) x))
  rw [RectPivot.damped h.ortho h.intertwine h.aligned h.pad h.forward, multiplier, map_sub]
  conv_lhs => lhs; rw [h.support]
  rfl

end Active
end Fast.RectCore
