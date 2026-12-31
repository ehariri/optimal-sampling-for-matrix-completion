import Fast.GaussianAdaptive

/-!
# Measurable projected tests without choosing singular vectors

The leading width-r band of the input may have ties. The analysis only
needs one such band to pass the Gaussian test. Parameterize all possible
left and right frames in a product of compact balls. The test that some
ordered band passes is closed, so the probability proof works without
measurability of any singular-vector selection or inverse witness.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.MaskAverage MeasureTheory
noncomputable section
namespace Fast.Gaussian

variable {n r : ℕ} {Y : Sq n}

def Ordered (b : Band Y r) : Prop := ∀ x, ‖b.rest‖ * ‖x‖ ≤ ‖b.S x‖

/-- A vacuous condition if the input did not come with a leading band.
At each local numerical step the band is provided by the sketch data. -/
def Pass (Y : Sq n) (g : Draw n r) : Prop :=
  (∃ b : Band Y r, Ordered b) → ∃ b : Band Y r, Ordered b ∧ Good b.V g

abbrev Ball (n r : ℕ) := ↥(Metric.closedBall (0 : Block n r) 1)
abbrev Pair (n r : ℕ) := Ball n r × Ball n r

def coord (Y : Sq n) (U V : Block n r) : Sq r := (U†).comp (Y.comp V)

def admissible (Y : Sq n) (U V : Block n r) : Prop :=
  Ortho U ∧ Ortho V ∧
  (coord Y U V)† = coord Y U V ∧
  Y.comp V = U.comp (coord Y U V) ∧
  (Y†).comp U = V.comp (coord Y U V) ∧
  ∀ x, ‖Y.comp (off V)‖ * ‖x‖ ≤ ‖coord Y U V x‖

theorem admissible_of_ordered (b : Band Y r) (hb : Ordered b) : admissible Y b.U b.V := by
  have h : coord Y b.U b.V = b.S := by
    rw [coord, b.forward, ← comp_assoc, b.left.gram, id_comp]
  unfold admissible
  rw [h, b.right_low]
  exact ⟨b.left, b.right, b.symmetric, b.forward, b.backward, hb⟩

theorem exists_ordered {U V : Block n r} (h : admissible Y U V) :
    ∃ b : Band Y r, Ordered b ∧ b.V = V := by
  obtain ⟨hu,hv,hs,hf,hb,ho⟩ := h
  let b : Band Y r := ⟨U,V,coord Y U V,hu,hv,hs,hf,hb⟩
  refine ⟨b, ?_, rfl⟩
  unfold Ordered
  rw [← b.right_low]
  exact ho

def asBall (U : Block n r) (hu : Ortho U) : Ball n r :=
  ⟨U, by simpa [Metric.mem_closedBall] using hu.norm⟩

theorem exists_iff_pair (Y : Sq n) (P : Block n r → Prop) :
    (∃ b : Band Y r, Ordered b ∧ P b.V) ↔
      ∃ p : Pair n r, admissible Y p.1.val p.2.val ∧ P p.2.val := by
  constructor
  · rintro ⟨b,hb,hp⟩
    exact ⟨(asBall b.U b.left, asBall b.V b.right), admissible_of_ordered b hb, hp⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨b,hb,he⟩ := exists_ordered hp
    exact ⟨b,hb, he.symm ▸ h⟩

section Topology
variable {A : Type*} [TopologicalSpace A]

theorem ortho_closed {U : A → Block n r} (hU : Continuous U) :
    IsClosed {a | Ortho (U a)} := by
  unfold Ortho
  rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_eq (hU.clm_apply continuous_const).norm continuous_const

theorem admissible_closed {Y : A → Sq n} {U V : A → Block n r}
    (hY : Continuous Y) (hU : Continuous U) (hV : Continuous V) :
    IsClosed {a | admissible (Y a) (U a) (V a)} := by
  have hy : Continuous (fun a => (Y a)†) := adjoint.continuous.comp hY
  have hu : Continuous (fun a => (U a)†) := adjoint.continuous.comp hU
  have hv : Continuous (fun a => (V a)†) := adjoint.continuous.comp hV
  have hs : Continuous (fun a => coord (Y a) (U a) (V a)) := hu.clm_comp (hY.clm_comp hV)
  have ht : Continuous (fun a => (coord (Y a) (U a) (V a))†) := adjoint.continuous.comp hs
  have ho : Continuous (fun a => off (V a)) := continuous_const.sub (hV.clm_comp hv)
  simp only [admissible, Set.setOf_and, Set.setOf_forall]
  refine (ortho_closed hU).inter ((ortho_closed hV).inter ((isClosed_eq ht hs).inter
    ((isClosed_eq (hY.clm_comp hV) (hU.clm_comp hs)).inter
    ((isClosed_eq (hy.clm_comp hU) (hV.clm_comp hs)).inter ?_))))
  exact isClosed_iInter fun _ => isClosed_le ((hY.clm_comp ho).norm.mul continuous_const)
    (hs.clm_apply continuous_const).norm

theorem exists_closed {Y : A → Sq n} (hY : Continuous Y) (P : A → Block n r → Prop)
    (hP : IsClosed {p : A × Block n r | P p.1 p.2}) :
    IsClosed {a | ∃ b : Band (Y a) r, Ordered b ∧ P a b.V} := by
  let U : A × Pair n r → Block n r := fun p => p.2.1.val
  let V : A × Pair n r → Block n r := fun p => p.2.2.val
  have hU : Continuous U := continuous_subtype_val.comp continuous_snd.fst
  have hV : Continuous V := continuous_subtype_val.comp continuous_snd.snd
  let E := {p : A × Pair n r | admissible (Y p.1) (U p) (V p) ∧ P p.1 (V p)}
  have hE : IsClosed E :=
    (admissible_closed (hY.comp continuous_fst) hU hV).inter
      (hP.preimage (continuous_fst.prodMk hV))
  have he : {a | ∃ b : Band (Y a) r, Ordered b ∧ P a b.V} = Prod.fst '' E := by
    ext a
    rw [Set.mem_setOf_eq, exists_iff_pair]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨(a,p),hp,rfl⟩
    · rintro ⟨⟨a,p⟩,hp,rfl⟩
      exact ⟨p,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hE

end Topology

theorem pass_measurable : MeasurableSet {p : Draw n r × Sq n | Pass p.2 p.1} := by
  have h₁ : IsClosed {p : Draw n r × Sq n | ∃ b : Band p.2 r, Ordered b} := by
    simpa only [and_true] using exists_closed (n := n) (r := r)
      (Y := fun p : Draw n r × Sq n => p.2) continuous_snd (fun _ _ => True) (by simp)
  have h₂ : IsClosed {p : Draw n r × Sq n | ∃ b : Band p.2 r, Ordered b ∧ Good b.V p.1} := by
    apply exists_closed continuous_snd (fun p V => Good V p.1)
    have hC := (open_failure (n := n) (r := r)).isClosed_compl.preimage
      (show Continuous (fun z : (Draw n r × Sq n) × Block n r => (z.1.1,z.2)) from
        continuous_fst.fst.prodMk continuous_snd)
    simpa [Set.preimage,Set.compl_setOf] using hC
  simp only [Pass, imp_iff_not_or, Set.setOf_or]
  exact h₁.measurableSet.compl.union h₂.measurableSet

end Fast.Gaussian
