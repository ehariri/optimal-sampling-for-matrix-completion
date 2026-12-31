import Fast.NumericsFrame

/-!
# The compressed input and its two supporting spaces

All statements concern normalized operators, with the current dyadic
scale divided out. P is the left sketch projection. The input used for
comparison keeps the entire upper singular block and changes only the
lower block. This avoids any factor involving the largest singular value.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n q l k : ℕ} {Y P : Sq n} {τ : ℝ}

/-- A simultaneous left/right singular block. -/
structure Band (Y : Sq n) (q : ℕ) where
  U : Block n q
  V : Block n q
  S : Sq q
  left : Ortho U
  right : Ortho V
  symmetric : S† = S
  forward : Y.comp V = U.comp S
  backward : (Y†).comp U = V.comp S

namespace Band
variable (d : Band Y q)

def top := (d.U.comp d.S).comp (d.V†)
def rest := Y - d.top

theorem top_right : Y.comp (onto d.V) = d.top := by
  rw [top, onto, ← comp_assoc, d.forward]

theorem top_left : (onto d.U).comp Y = d.top := by
  have h := congrArg (fun T : Block n q => T†) d.backward
  simp only [adjoint_comp, adjoint_adjoint, d.symmetric] at h
  rw [onto, comp_assoc, h, top, comp_assoc]

theorem left_low : (off d.U).comp Y = d.rest := by
  rw [off, sub_comp, id_comp, d.top_left, rest]

theorem right_low : Y.comp (off d.V) = d.rest := by
  rw [off, comp_sub, comp_id, d.top_right, rest]

theorem low_left : (off d.U).comp d.rest = d.rest := by
  rw [← d.left_low, ← comp_assoc, off_idem d.left]

theorem low_right : d.rest.comp (off d.V) = d.rest := by
  rw [← d.right_low, comp_assoc, off_idem d.right]

theorem annihilate : (d.U†).comp d.rest = 0 := by
  rw [← d.left_low, ← comp_assoc, off, comp_sub, comp_id, onto, ← comp_assoc (d.U†),
    d.left.gram, id_comp, sub_self, zero_comp]

theorem reduce : Y.comp (off d.V) = (off d.U).comp Y := by
  rw [d.right_low, d.left_low]

theorem reduce_adj : (Y†).comp (off d.U) = (off d.V).comp (Y†) := by
  simpa only [adjoint_comp, off_adjoint] using congrArg
    (fun T : Sq n => T†) d.reduce.symm

theorem low_adj : ‖(Y†).comp (off d.U)‖ = ‖d.rest‖ := by
  rw [← d.left_low, ← adjoint.norm_map ((off d.U).comp Y), adjoint_comp, off_adjoint]

end Band

/-- The selected input block above 1/4. The inverse on this block
need not be used by the algorithm. -/
structure Plus (Y : Sq n) (q : ℕ) extends Band Y q where
  R : Sq q
  inv : S.comp R = ContinuousLinearMap.id ℝ (Row q)
  inverse_bound : ‖R‖ ≤ 4
  tail : ‖toBand.rest‖ ≤ 1/4

/-- The block retained for analysis of the compressed supports. -/
structure Middle (C : Sq n) (k : ℕ) extends Band C k where
  floor : ∀ x, 3 / 8 * ‖x‖ ≤ ‖S x‖
  tail : ‖toBand.rest‖ ≤ 3 / 8

structure Projection (P : Sq n) : Prop where
  symmetric : P† = P
  small : ‖P‖ ≤ 1
  residual : ‖ContinuousLinearMap.id ℝ (Row n) - P‖ ≤ 1

def outside (P : Sq n) := ContinuousLinearMap.id ℝ (Row n) - P

namespace Plus
variable (d : Plus Y q)

/-- A deterministic starting-block certificate. The low pair can be
smaller than the complement of the selected input block when the start
is lifted through a larger leading space. -/
structure Start (d : Plus Y q) (P : Sq n) (τ : ℝ) where
  it : ℕ
  β : ℝ
  lowL : Sq n
  lowR : Sq n
  E : Block n q
  reduce : Y.comp lowR = lowL.comp Y
  reduce_adj : (Y†).comp lowL = lowR.comp (Y†)
  lower : ‖Y.comp lowR‖ ≤ β
  lower_adj : ‖(Y†).comp lowL‖ ≤ β
  error_low : lowR.comp E = E
  span : (outside P).comp ((Power.sketch Y (Y†) it).comp (d.V + E)) = 0
  margin : β * (β * 4) ^ (2 * it) * ‖E‖ ≤ τ

theorem weighted (p : Projection P) (s : Start d P τ) :
    ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ :=
  (Power.weighted_projection s.it d.forward d.backward d.inv d.inverse_bound
    s.reduce s.reduce_adj s.lower s.lower_adj s.error_low p.residual s.span).trans s.margin

theorem unweighted (hw : ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ) :
    ‖(outside P).comp d.U‖ ≤ 4 * τ := by
  have he : ((outside P).comp (d.U.comp d.S)).comp d.R = (outside P).comp d.U := by
    rw [comp_assoc, comp_assoc, d.inv, comp_id]
  rw [← he, mul_comm 4]
  exact (opNorm_comp_le _ _).trans (mul_le_mul hw d.inverse_bound (norm_nonneg _)
    ((norm_nonneg _).trans hw))

/-- A warm block may be any matrix close to V whose powered image lies
in the sketch. -/
def warm {G : Block n q} (l : ℕ) {β : ℝ} (hβ : ‖d.toBand.rest‖ ≤ β)
    (hnear : ‖G - d.V‖ ≤ 1/2)
    (hspan : (outside P).comp ((Power.sketch Y (Y†) l).comp G) = 0)
    (hmargin : β * (β * 4) ^ (2*l) * (2 * ‖G - d.V‖) ≤ τ) :
    Nonempty (Start d P τ) := by
  obtain ⟨J, E, he, hl, hb⟩ := Power.correct_basis d.right.gram
    (show off d.V = _ from rfl) d.right.dual d.right.compl hnear
  have hβ₀ := (norm_nonneg _).trans hβ
  refine ⟨⟨l, β, off d.U, off d.V, E, d.toBand.reduce, d.toBand.reduce_adj,
    ?_, ?_, hl, ?_,
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans hmargin⟩⟩
  · rw [d.toBand.right_low]; exact hβ
  · rw [d.toBand.low_adj]; exact hβ
  · rw [he, ← comp_assoc (Power.sketch Y (Y†) l) G J, ← comp_assoc, hspan, zero_comp]

/-- From a tall starting block and a right lift on the high coordinates. -/
theorem lifted {G : Block n l} {J : Block l q} {X Z : Sq n}
    (it : ℕ) {β : ℝ} (hy : Y.comp Z = X.comp Y)
    (hyt : (Y†).comp X = Z.comp (Y†)) (ha : ‖Y.comp Z‖ ≤ β)
    (hb : ‖(Y†).comp X‖ ≤ β) (hz : Z.comp Z = Z)
    (hlift : (G - Z.comp G).comp J = d.V)
    (hspan : (outside P).comp ((Power.sketch Y (Y†) it).comp G) = 0)
    (margin : β * (β * 4) ^ (2*it) * (‖Z.comp G‖ * ‖J‖) ≤ τ) :
    Nonempty (Start d P τ) := by
  have hβ := (norm_nonneg _).trans ha
  let E := (Z.comp G).comp J
  have he : d.V + E = G.comp J := by rw [← hlift, sub_comp]; exact sub_add_cancel _ _
  refine ⟨⟨it, β, X, Z, E, hy, hyt, ha, hb, ?_, ?_,
    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (by positivity)).trans margin⟩⟩
  · unfold E
    rw [← comp_assoc, ← comp_assoc Z Z, hz]
  · rw [he, ← comp_assoc (Power.sketch Y (Y†) it) G J, ← comp_assoc, hspan, zero_comp]

/-- A surrogate with the same high block as Y. -/
def surrogate (P : Sq n) := d.toBand.top + (off d.U).comp (P.comp d.toBand.rest)

theorem high_error (hw : ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ) :
    ‖P.comp d.toBand.top - d.toBand.top‖ ≤ τ := by
  have hs : ‖(outside P).comp d.toBand.top‖ ≤ τ := by
    rw [Band.top, ← comp_assoc]
    exact (right_bound d.right.dual _).trans hw
  rw [outside, sub_comp, id_comp, norm_sub_rev] at hs
  exact hs

theorem low_error (p : Projection P) (hw : ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ) :
    ‖(onto d.U).comp (P.comp d.toBand.rest)‖ ≤ τ := by
  have he : (d.U†).comp (P.comp d.toBand.rest) =
      -((((outside P).comp d.U)†).comp d.toBand.rest) := by
    rw [adjoint_comp, outside, map_sub, adjoint_id, p.symmetric, comp_assoc,
      sub_comp, id_comp, comp_sub, d.toBand.annihilate, zero_sub, neg_neg]
  rw [onto, comp_assoc, he, comp_neg, norm_neg]
  apply (left_bound d.left.norm _).trans
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_mul (d.unweighted hw) d.tail (norm_nonneg _)
    ((norm_nonneg _).trans (d.unweighted hw))).trans_eq (by ring)

theorem compressed_error (p : Projection P) (hw : ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ) :
    ‖P.comp Y - d.surrogate P‖ ≤ 2 * τ := by
  have he : P.comp Y - d.surrogate P = (P.comp d.toBand.top - d.toBand.top) +
      (onto d.U).comp (P.comp d.toBand.rest) := by
    rw [surrogate, off, sub_comp, id_comp, Band.rest, comp_sub]
    abel
  rw [he, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (d.high_error hw) (d.low_error p hw))

theorem surrogate_block (p : Projection P) :
    (off d.U).comp (d.surrogate P) =
        ((off d.U).comp (d.surrogate P)).comp (off d.V) ∧
    (off d.V).comp ((d.surrogate P)†) =
        ((off d.V).comp ((d.surrogate P)†)).comp (off d.U) ∧
    ‖(off d.U).comp (d.surrogate P)‖ ≤ 1/4 ∧
    ‖(off d.V).comp ((d.surrogate P)†)‖ ≤ 1/4 := by
  let A := (off d.U).comp (P.comp d.toBand.rest)
  have hl : (off d.U).comp (d.surrogate P) = A := by
    rw [surrogate, comp_add, ← comp_assoc (off d.U) (off d.U), off_idem d.left,
      Band.top, ← comp_assoc, ← comp_assoc, d.left.exact, zero_comp, zero_comp, zero_add]
  have hr : (d.surrogate P).comp (off d.V) = A := by
    have hV : (d.V†).comp (off d.V) = 0 := by
      simpa only [adjoint_comp, off_adjoint, map_zero] using
        congrArg (fun T : Block n q => T†) d.right.exact
    rw [surrogate, add_comp, Band.top, comp_assoc, hV, comp_zero, zero_add,
      comp_assoc, comp_assoc, d.toBand.low_right]
  have hadj : (off d.V).comp ((d.surrogate P)†) = (A†) := by
    simpa only [adjoint_comp, off_adjoint] using congrArg (fun T : Sq n => T†) hr
  have hb : ‖A‖ ≤ 1/4 :=
    (left_bound d.left.compl _).trans ((left_bound p.small _).trans d.tail)
  rw [hl, hadj, adjoint.norm_map]
  refine ⟨?_, ?_, hb, hb⟩
  · unfold A; rw [comp_assoc, comp_assoc, d.toBand.low_right]
  · have he : (off d.U).comp A = A := by
      unfold A; rw [← comp_assoc, off_idem d.left]
    simpa only [adjoint_comp, off_adjoint] using congrArg (fun T : Sq n => T†) he.symm

theorem middle_leakage (p : Projection P) (hw : ‖(outside P).comp (d.U.comp d.S)‖ ≤ τ)
    (c : Middle (P.comp Y) k) :
    ‖(off d.U).comp c.U‖ ≤ 16*τ ∧ ‖(off d.V).comp c.V‖ ≤ 16*τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := d.surrogate_block p
  have he := d.compressed_error p hw
  have hr : ‖(d.surrogate P).comp c.V - c.U.comp c.S‖ ≤ 2 * τ := by
    rw [← c.forward, ← sub_comp]
    exact (right_bound c.right.norm _).trans ((norm_sub_rev _ _).le.trans he)
  have hl : ‖((d.surrogate P)†).comp c.U - c.V.comp c.S‖ ≤ 2 * τ := by
    rw [← c.backward, ← sub_comp, ← map_sub]
    apply (right_bound c.left.norm _).trans
    rw [adjoint.norm_map, norm_sub_rev]
    exact he
  have hx := Power.two_block_leakage c.floor d.left.compl d.right.compl
    h₁ h₂ h₃ h₄ c.U c.V
  exact max_le_iff.mp (hx.trans ((mul_le_mul_of_nonneg_left (max_le hr hl)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)))

end Plus

theorem combine_leakage {L : Block n q} {M : Block n k} {V : Block n l} {a b : ℝ}
    (hl : Ortho L) (hm : Ortho M) (hv : Ortho V)
    (ha : ‖(off L).comp M‖ ≤ a) (hb : ‖(off M).comp V‖ ≤ b) :
    ‖(off L).comp V‖ ≤ a + b := by
  have he : (off L).comp V = ((off L).comp M).comp ((M†).comp V) +
      (off L).comp ((off M).comp V) := by
    rw [split M, comp_sub, comp_assoc (off L) M, add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((right_bound ((left_bound hm.dual V).trans hv.norm) _).trans ha)
    ((left_bound hl.compl _).trans hb))

end Fast.Numerics
