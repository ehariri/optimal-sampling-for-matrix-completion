import Fast.ComputeGram
import Fast.ComputeQR
import Fast.ComputePivot

/-!
# A total pivot trace

The active coordinates are the thin basis of the row support. An
orthonormal completion is used to type the calculation on the ambient
space. The inverse on this completion is the identity and none of the
padding columns is ever selected by the pivot rule.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n q : ℕ} {W : Block n q}

/-- Complete the active columns, indexed by the first q positions.
The completion is never an input to the active pivot choices. -/
theorem completion (ho : Ortho W) (hq : q ≤ n) :
    ∃ U : ONB n, ∀ i : Fin q, U (Fin.castLE hq i) = W (EuclideanSpace.single i 1) := by
  let f := Fin.castLE hq
  let a (i : Fin q) := W (EuclideanSpace.single i 1)
  have ha : Orthonormal ℝ a := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show a i = _ from rfl,show a j = _ from rfl,ho.inner]
    exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single i j
  have hi := Fin.castLE_injective hq
  let e := Equiv.ofInjective f hi
  let v := Function.extend f a (fun _ => 0)
  have he : (Set.range f).restrict v = a ∘ e.symm := by
    funext k
    obtain ⟨i,rfl⟩ := e.surjective k
    rw [Function.comp_apply,e.symm_apply_apply]
    change v (f i) = a i
    exact hi.extend_apply a (fun _ => 0) i
  have hv : Orthonormal ℝ ((Set.range f).restrict v) := by
    rw [he]
    exact ha.comp _ e.symm.injective
  obtain ⟨U,hU⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Row,Fast.Transport.Vec])
  exact ⟨U,fun i => (hU _ ⟨i,rfl⟩).trans (hi.extend_apply a _ i)⟩

def active (hq : q ≤ n) := univ.image (Fin.castLE hq)

@[simp] theorem active_card (hq : q ≤ n) : (active hq).card = q := by
  rw [active,card_image_of_injective _ (Fin.castLE_injective hq),card_univ,Fintype.card_fin]

theorem padded_compressed (C : Sq n) (hq : q ≤ n) {U : ONB n}
    (he : ∀ i : Fin q, U (Fin.castLE hq i) = W (EuclideanSpace.single i 1)) :
    Padded (compressed C W) (active hq) U := by
  intro k hk
  apply gram_fixed
  apply PiLp.ext
  intro i
  have hn : Fin.castLE hq i ≠ k := fun h => hk (mem_image.mpr ⟨i,mem_univ i,h⟩)
  have hv : ⟪U (Fin.castLE hq i),U k⟫ = 0 := U.orthonormal.2 hn
  rw [he,← adjoint_inner_right,EuclideanSpace.inner_single_left,map_one,one_mul] at hv
  exact hv


/-- Run the deterministic rotation schedule on a supplied row support.
The basis width need only be an upper bound on the rank. -/
def fromBlock (C : Sq n) (b c : ℕ) (W : Block n q) (ho : Ortho W)
    (hk : (off W).comp (C†) = 0) (hq : q ≤ n) (hb : q ≤ b) : Trace C b c :=
  let U := (completion ho hq).choose
  let hp : Padded (compressed C W) (active hq) U :=
    padded_compressed C hq (completion ho hq).choose_spec
  let hs := gram_symmetric hk
  { B := compressed C W
    inverse := gram_inverse hk
    A := active hq
    size := by rw [active_card]; exact hb
    V := fun t => (evolve hs hp t).val
    padded := hp
    step := fun t _ => evolve_step hs hp t }

/-- Generic form for arbitrary C under a row-rank bound. -/
def buildTrace (C : Sq n) (b c : ℕ)
    (hr : Module.finrank ℝ (LinearMap.range (C†).toLinearMap) ≤ b) : Trace C b c := by
  let d := Thin.qr (C†)
  refine fromBlock C b c d.Q d.iso (d.kill le_rfl) ?_ (d.width_eq.le.trans hr)
  rw [d.width_eq]
  simpa only [Row,Fast.Transport.Vec,finrank_euclideanSpace_fin] using
    (LinearMap.range (C†).toLinearMap).finrank_le

theorem trace_exists (C : Sq n) (b c : ℕ)
    (hr : Module.finrank ℝ (LinearMap.range (C†).toLinearMap) ≤ b) :
    Nonempty (Trace C b c) := ⟨buildTrace C b c hr⟩

end Fast.Numerics.Pivot

