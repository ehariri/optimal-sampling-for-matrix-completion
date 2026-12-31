import Fast.NumericsPower

/-!
# The small core through inverse Gram operators

The core C is expressed in ambient coordinates, padded by zero on the
orthogonal complements of the two thin bases. Inverse Gram operators
act as the identity on those complements. The algebra uses this padding
only for comparison. No upper bound on the norm of C is assumed.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n q l k s t : ℕ} {C H : Sq n} {L : Block n l} {R : Block n s}
    {ζ χ : ℝ}

def Middle.transpose (d : Middle C k) : Middle (C†) k where
  U := d.V
  V := d.U
  S := d.S
  left := d.right
  right := d.left
  symmetric := d.symmetric
  forward := d.backward
  backward := by rw [adjoint_adjoint]; exact d.forward
  floor := d.floor
  tail := by
    have he : d.toBand.rest† = (C†) - (d.V.comp d.S).comp (d.U†) := by
      rw [Band.rest, map_sub, Band.top, adjoint_comp, adjoint_comp, adjoint_adjoint,
        d.symmetric, comp_assoc]
    change ‖(C†) - (d.V.comp d.S).comp (d.U†)‖ ≤ _
    rw [← he, adjoint.norm_map]
    exact d.tail

/-- A right inverse Gram operator B, its diagonalized approximation A,
and a frame Q for the part of A at or below 4/5. -/
structure Screen (C : Sq n) (q : ℕ) (ζ : ℝ) where
  B : Sq n
  A : Sq n
  Q : Block n q
  T : Sq q
  inverse : B + (C†).comp (C.comp B) = ContinuousLinearMap.id ℝ (Row n)
  jacobi : ‖B-A‖ ≤ ζ
  iso : Ortho Q
  retained : A.comp Q = Q.comp T
  keep : ‖T‖ ≤ 4/5
  drop : ∀ x, 4/5 * ‖off Q x‖ ≤ ‖off Q (A x)‖

namespace Screen
variable (g : Screen C q ζ)

theorem damping : ‖C.comp g.B‖ ≤ 1/2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  let y := g.B x
  have h : y + (C†) (C y) = x := by
    simpa only [add_apply, comp_apply, id_apply] using
      congrArg (fun D : Sq n => D x) g.inverse
  have hp : ‖y‖^2 + ‖C y‖^2 = ⟪x,y⟫ := by
    conv => rhs; lhs; rw [← h]
    rw [inner_add_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  change ‖C y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hp, real_inner_le_norm x y, sq_nonneg (‖y‖ - ‖x‖ / 2)]

/-- Inverse Gram eigenvalues on the low part are at least 64/73. -/
theorem low_inverse (d : Middle C k) (X : Block n t) :
    ‖(off d.V).comp X‖ ≤ (73 / 64) * ‖(off d.V).comp (g.B.comp X)‖ := by
  let W := (off d.V).comp (g.B.comp X)
  have heq : (off d.V).comp X = W +
      ((C†).comp (off d.U)).comp ((C.comp (off d.V)).comp W) := by
    have h₁ : (off d.V).comp W = W := by
      unfold W; rw [← comp_assoc, off_idem d.right]
    have h₂ : (C.comp (off d.V)).comp W = (off d.U).comp (C.comp (g.B.comp X)) := by
      rw [comp_assoc, h₁]
      unfold W
      rw [← comp_assoc C, d.toBand.reduce, comp_assoc]
    rw [h₂, comp_assoc (C†), ← comp_assoc (off d.U) (off d.U), off_idem d.left,
      ← comp_assoc (C†) (off d.U), d.toBand.reduce_adj, comp_assoc]
    calc
      (off d.V).comp X =
          (off d.V).comp ((g.B + (C†).comp (C.comp g.B)).comp X) := by
        rw [g.inverse, id_comp]
      _ = _ := by simp only [add_comp, comp_add, comp_assoc, W]
  have hlow : ‖C.comp (off d.V)‖ ≤ 3/8 := by rw [d.toBand.right_low]; exact d.tail
  have hlow' : ‖(C†).comp (off d.U)‖ ≤ 3/8 := by rw [d.toBand.low_adj]; exact d.tail
  rw [heq]
  apply (norm_add_le _ _).trans
  have h₃ := (opNorm_comp_le (C.comp (off d.V)) W).trans (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))
  have h₄ := (opNorm_comp_le ((C†).comp (off d.U)) ((C.comp (off d.V)).comp W)).trans
    (mul_le_mul hlow' h₃ (norm_nonneg _) (by norm_num))
  change _ ≤ 73 / 64 * ‖W‖
  linarith only [h₄]

theorem low_slack (d : Middle C k) : ‖(off d.V).comp g.Q‖ ≤ 20 * ζ := by
  let X := (off d.V).comp (g.B.comp g.Q)
  let Z := (off d.V).comp g.Q
  have hd : ‖X - Z.comp g.T‖ ≤ ζ := by
    have heq : X - Z.comp g.T = (off d.V).comp ((g.B - g.A).comp g.Q) := by
      rw [sub_comp, g.retained, comp_sub]
      unfold X Z
      rw [comp_assoc]
    rw [heq]
    exact (left_bound d.right.compl _).trans ((right_bound g.iso.norm _).trans g.jacobi)
  have hz : ‖Z.comp g.T‖ ≤ ‖Z‖ * (4/5) :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left g.keep (norm_nonneg _))
  have hlo : ‖Z‖ ≤ 73/64 * ‖X‖ := g.low_inverse d g.Q
  change ‖Z‖ ≤ _
  linarith only [norm_le_norm_sub_add X (Z.comp g.T), hd, hz, hlo, norm_nonneg Z]

/-- The opposite comparison at inverse Gram eigenvalues at most 1/2. -/
theorem high_slack {V : Block n t} {D : Sq t} (hv : Ortho V)
    (he : g.B.comp V = V.comp D) (hd : ‖D‖ ≤ 1/2) :
    ‖(off g.Q).comp V‖ ≤ 20 * ζ := by
  let Z := (off g.Q).comp V
  let X := (off g.Q).comp (g.A.comp V)
  have h₁ : 4/5 * ‖Z‖ ≤ ‖X‖ := by
    have h₂ : ‖Z‖ ≤ 5/4 * ‖X‖ := by
      apply opNorm_le_bound _ (by positivity)
      intro x
      have hl : 4/5 * ‖Z x‖ ≤ ‖X x‖ := g.drop (V x)
      linarith only [hl, X.le_opNorm x]
    linarith only [h₂]
  have herr : ‖Z.comp D - X‖ ≤ ζ := by
    have heq : Z.comp D - X = (off g.Q).comp ((g.B - g.A).comp V) := by
      rw [sub_comp, he, comp_sub]
      unfold X Z
      rw [comp_assoc]
    rw [heq]
    exact (left_bound g.iso.compl _).trans ((right_bound hv.norm _).trans g.jacobi)
  have hz : ‖Z.comp D‖ ≤ ‖Z‖ * (1/2) :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [norm_sub_rev] at herr
  change ‖Z‖ ≤ _
  linarith only [h₁, herr, hz, norm_le_norm_sub_add X (Z.comp D), norm_nonneg Z]

/-- Applying C to retained directions gives a well-conditioned basis from below. -/
theorem lower (d : Middle C k) (hζ : ζ ≤ 1/200) (x : Row q) :
    1/3 * ‖x‖ ≤ ‖C (g.Q x)‖ := by
  have hs := ((off d.V).comp g.Q).le_of_opNorm_le (g.low_slack d) x
  rw [split, sub_apply, comp_apply] at hs
  have hl : ‖x‖ - ‖(d.V†) (g.Q x)‖ ≤ 20*ζ * ‖x‖ := by
    have h := (norm_sub_norm_le _ _).trans hs
    rw [g.iso, d.right, comp_apply] at h
    exact h
  have he : (d.U†).comp C = d.S.comp (d.V†) := by
    simpa only [adjoint_comp, adjoint_adjoint, d.symmetric] using
      congrArg (fun T : Block n k => T†) d.backward
  have hpre : ‖d.S ((d.V†) (g.Q x))‖ ≤ ‖C (g.Q x)‖ := by
    change ‖(d.S.comp (d.V†)) (g.Q x)‖ ≤ _
    rw [← he, comp_apply]
    exact ((d.U†).le_of_opNorm_le d.left.dual _).trans_eq (one_mul _)
  linarith only [hl, hpre, d.floor ((d.V†) (g.Q x)),
    mul_le_mul_of_nonneg_right hζ (norm_nonneg x), norm_nonneg x]

/-- The two subspace inclusions for thin orthogonalization of C Q. -/
structure Support (g : Screen C q ζ) (L : Block n l) : Prop where
  iso : Ortho L
  from_columns : ∀ z, ∃ x, L z = C (g.Q x)
  spans : (off L).comp (C.comp g.Q) = 0

theorem support_leak (d : Middle C k) (hζ : ζ ≤ 1/200) (hL : g.Support L) :
    ‖(off d.U).comp L‖ ≤ 23 * ζ := by
  have hp := (norm_nonneg _).trans g.jacobi
  have hlow : ‖C.comp (off d.V)‖ ≤ 3/8 := by rw [d.toBand.right_low]; exact d.tail
  have he : (off d.U).comp (C.comp g.Q) = (C.comp (off d.V)).comp ((off d.V).comp g.Q) := by
    rw [← comp_assoc, ← d.toBand.reduce, comp_assoc C, comp_assoc C,
      ← comp_assoc (off d.V), off_idem d.right]
  have hb : ‖(off d.U).comp (C.comp g.Q)‖ ≤ 3/8 * (20 * ζ) := by
    rw [he]
    exact (opNorm_comp_le _ _).trans (mul_le_mul hlow (g.low_slack d)
      (norm_nonneg _) (by norm_num))
  apply opNorm_le_bound _ (by positivity)
  intro z
  obtain ⟨x, hx⟩ := hL.from_columns z
  have hl := g.lower d hζ x
  rw [← hx, hL.iso] at hl
  rw [comp_apply, hx]
  have h := ((off d.U).comp (C.comp g.Q)).le_of_opNorm_le hb x
  change ‖((off d.U).comp (C.comp g.Q)) x‖ ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hl hp, mul_nonneg hp (norm_nonneg z)]

/-- How the smooth cutoff is supported on the block above one.
The factor M permits arbitrary attenuation on that block. -/
structure Active (g : Screen C q ζ) (H : Sq n) where
  width : ℕ
  V : Block n width
  D : Sq width
  M : Block width n
  iso : Ortho V
  eigen : g.B.comp V = V.comp D
  upper : ‖D‖ ≤ 1/2
  small : ‖C.comp (off V)‖ ≤ 1
  attenuate : ‖M‖ ≤ 1
  filter : H = (C.comp V).comp M

/-- Capturing the weighted active left block uses the corrected basis.
No error term is multiplied by the norm of the full input. -/
theorem capture (hζ : ζ ≤ 1/200) (hL : g.Support L) (a : g.Active H) :
    ‖(off L).comp H‖ ≤ 40 * ζ := by
  let G := (onto g.Q).comp a.V
  have hG : ‖G - a.V‖ ≤ 20 * ζ := by
    rw [norm_sub_rev]
    have hh := g.high_slack a.iso a.eigen a.upper
    rw [off, sub_comp, id_comp] at hh
    exact hh
  obtain ⟨J, E, he, hlow, herr⟩ := Power.correct_basis a.iso.gram
    (show off a.V = _ from rfl) a.iso.dual a.iso.compl
    (show ‖G - a.V‖ ≤ 1/2 by linarith only [hG, hζ])
  have hz : (off L).comp (C.comp G) = 0 := by
    unfold G onto
    rw [comp_assoc g.Q, ← comp_assoc C g.Q, ← comp_assoc (off L),
      hL.spans, zero_comp]
  have heq : (off L).comp (C.comp a.V) = -(off L).comp (C.comp E) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← comp_add, ← comp_add, he, ← comp_assoc C G, ← comp_assoc (off L), hz, zero_comp]
  have hce : ‖C.comp E‖ ≤ ‖E‖ := by
    have h := left_bound a.small E
    rw [comp_assoc, hlow] at h
    exact h
  rw [a.filter, ← comp_assoc (off L)]
  apply (right_bound a.attenuate _).trans
  rw [heq, norm_neg]
  exact (left_bound hL.iso.compl _).trans (hce.trans
    (herr.trans (by linarith only [hG])))

end Screen
end Fast.Numerics
