import Fast.RectCoreFinish

/-!
# Thin implementation of the physical update

Reuse the transpose block from the second QR for the core. Compute
both candidate QRs and both support projections in the compressed
coordinates. Only the two final thin products have physical output
dimensions. The equality here includes the stored right factor and
the fallback when either width exceeds the rank budget.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.RectQR Fast.RectCore
noncomputable section
namespace Fast.RectCost

variable {a b l q i j r c t : ℕ}

theorem retained_product (U : Block a l) (T : Block a b) (V : Block b q) :
    matrix U T V = (((T†).comp U)†).comp V := by
  rw [matrix,adjoint_comp,adjoint_adjoint,comp_assoc]

def panel (D : Block l q) (t : ℕ) := Thin.qr (D.comp (activeFrame D t))

theorem candidate_panel {U : Block a l} (hu : Ortho U) (D : Block l q) (t : ℕ) :
    factor (candidate U D t).Q = factor (U.comp (panel D t).Q) := by
  rw [candidate,comp_assoc]
  exact qr_map hu _

def middle (z : ℝ) (A : Block l i) (B : Block q j) (F : Block l q) :=
  z • (A†).comp (F.comp B)

theorem projected {U : Block a l} {V : Block b q} (hu : Ortho U) (hv : Ortho V)
    (z : ℝ) (A : Block l i) (B : Block q j) (F : Block l q) :
    z • (onto (U.comp A)).comp ((U.comp (F.comp (V†))).comp (V.comp B)) =
      U.comp (A.comp (middle z A B F)) := by
  simp only [onto,middle,adjoint_comp,comp_assoc,comp_smul]
  rw [← comp_assoc (V†) V,hv.gram,id_comp,← comp_assoc (U†) U,hu.gram,id_comp]

private theorem composite_ortho {V : Block b q} {R : Block q j}
    (hv : Ortho V) (hr : Ortho R) : Ortho (V.comp R) := by
  intro x
  rw [comp_apply,hv,hr]

def thinFinish (r c : ℕ) (z : ℝ) (U : Block a l) (V : Block b q) (hv : Ortho V)
    (D : Block l q) : Factors a b r :=
  let t := Pivot.count (2*r) c
  let L := panel D t
  let R := panel (D†) t
  if ht : L.width ≤ r ∧ R.width ≤ r then
    let H := middle z L.Q R.Q (smallRaw D t c)
    ⟨R.width,U.comp (L.Q.comp H),V.comp R.Q,composite_ortho hv R.iso,ht.2⟩
  else ⟨0,0,0,(State.initial b r).iso,Nat.zero_le _⟩

theorem finish_eq (r c : ℕ) (z : ℝ) {U : Block a l} {V : Block b q}
    (hu : Ortho U) (hv : Ortho V) (D : Block l q) :
    finish r c z U V D = thinFinish r c z U V hv D := by
  apply record_inj
  rw [finish_record,candidate_panel hu,candidate_panel hv]
  simp only [emit,factor,thinFinish,liftedRaw]
  split
  · simp only [record,projected hu hv]
  · rfl

def thinStep (c : ℕ) (z : ℝ) (T : Block a b) (G : Block b r) (W : Block b q) :=
  let U := first T G W c
  let Z := (T†).comp U.Q
  let V := Thin.qr Z
  thinFinish r c z U.Q V.Q V.iso ((Z†).comp V.Q)

theorem step_eq (c : ℕ) (z : ℝ) (T : Block a b) (G : Block b r) (W : Block b q) :
    step c z T G W = thinStep c z T G W := by
  let U := first T G W c
  let V := second T U.Q
  exact (finish_eq r c z U.iso V.iso (matrix U.Q T V.Q)).trans
    (congrArg (thinFinish r c z U.Q V.Q V.iso) (retained_product U.Q T V.Q))

theorem panel_width (D : Block l q) (t : ℕ) :
    (panel D t).width ≤ (RectPivot.keep D t).card ∧
      (RectPivot.keep D t).card ≤ q :=
  ⟨Thin.qr_width (D.comp (activeFrame D t)), by simpa using Finset.card_le_univ (RectPivot.keep D t)⟩

theorem thin_sizes (D : Block l q) (t : ℕ) (hl : l ≤ 2*r) (hq : q ≤ 2*r) :
    (RectPivot.keep D t).card ≤ 2*r ∧ (RectPivot.keep (D†) t).card ≤ 2*r ∧
    (panel D t).width ≤ 2*r ∧ (panel (D†) t).width ≤ 2*r := by
  have hp := panel_width D t
  have ht := panel_width (D†) t
  exact ⟨hp.2.trans hq,ht.2.trans hl,hp.1.trans (hp.2.trans hq),ht.1.trans (ht.2.trans hl)⟩

end Fast.RectCost
