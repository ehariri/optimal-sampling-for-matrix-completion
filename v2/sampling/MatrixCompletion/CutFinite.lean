import MatrixCompletion.NAModel
import MatrixCompletion.CutHall

/-! # Finite allocation of the probability of each observation record

The right vertices in the fractional Hall problem are pairs of a mask and
a projected matrix. Targets outside the finite family receive zero mass.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

/-- Hall's criterion on projected images yields a common success allocation.
The capacity bound holds for every finite subset of each observation fiber,
including matrices outside the original family. -/
theorem cut_finite {n m : ℕ} (F : Finset (Mat n m)) (w : Weight n m) (q : ℝ) (hw : IsLaw w) (hq : 0 ≤ q)
    (cut : ∀ G ⊆ F, q * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card) :
    ∃ a : Mat n m → Sample n m → ℝ, (∀ X Ω, 0 ≤ a X Ω) ∧
      (∀ X ∈ F, q ≤ ∑ Ω, a X Ω) ∧
      (∀ (Ω : Sample n m) (Y : Mat n m) (G : Finset (Mat n m)),
        (∀ X ∈ G, sampleProj Ω X = Y) → ∑ X ∈ G, a X Ω ≤ w Ω) := by
  let J := Σ Ω : Sample n m, ↥(F.image (sampleProj Ω))
  letI : DecidableEq J := Classical.typeDecidableEq J
  let key (X : ↥F) (Ω : Sample n m) : J :=
    ⟨Ω,⟨sampleProj Ω X,mem_image_of_mem _ X.property⟩⟩
  let N (X : ↥F) := univ.image (key X)
  let cap (u : J) := w u.1
  -- Group the neighbors by mask and count the distinct projected matrices.
  have cuts (S : Finset ↥F) : q * S.card ≤ ∑ u ∈ S.biUnion N, cap u := by
    let G := S.image Subtype.val
    have sub : G ⊆ F := by
      intro X hx
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx
      exact x.property
    have eq : G.card = S.card := card_image_of_injective _ Subtype.val_injective
    rw [← eq, ← sum_fiberwise _ (fun u : J => u.1)]
    refine (cut G sub).trans (sum_le_sum fun Ω _ => ?_)
    let T := (S.biUnion N).filter fun u => u.1 = Ω
    have count : (G.image (sampleProj Ω)).card ≤ T.card := by
      refine card_le_card_of_surjOn (fun u : J => u.2.val) ?_
      intro Y hY
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
      refine ⟨key x Ω,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,?_⟩,rfl⟩,rfl⟩
      exact mem_image_of_mem _ (mem_univ _)
    calc
      _ ≤ w Ω * T.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (hw.1 Ω)
      _ = ∑ _ ∈ T, w Ω := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ = _ := sum_congr rfl fun u hu => congrArg w (mem_filter.mp hu).2.symm
  obtain ⟨p,pos,demand,supply⟩ := cut_hall N cap q (fun u => hw.1 u.1) hq cuts
  let a (X : Mat n m) (Ω : Sample n m) :=
    if h : X ∈ F then p ⟨X,h⟩ (key ⟨X,h⟩ Ω) else 0
  refine ⟨a,?_,?_,?_⟩
  · intro X Ω
    unfold a
    split
    · exact pos _ _
    · exact le_rfl
  · intro X hx
    let x : ↥F := ⟨X,hx⟩
    refine (demand x).trans_eq ?_
    have inj : Function.Injective (key x) :=
      fun _ _ e => congrArg (fun u : J => u.1) e
    unfold N
    rw [sum_image inj.injOn]
    refine sum_congr rfl fun Ω _ => ?_
    unfold a
    rw [dif_pos hx]
  · intro Ω Y G same
    -- Only members of F contribute, and all use the same right vertex.
    let T := G.subtype (· ∈ F)
    have eq : ∑ X ∈ G, a X Ω = ∑ x ∈ T, a x Ω := by
      unfold T
      rw [sum_subtype_eq_sum_filter (fun X => a X Ω)]
      refine (sum_filter_of_ne fun X _ nz => ?_).symm
      by_contra out
      exact nz (dif_neg out)
    rw [eq]
    rcases T.eq_empty_or_nonempty with empty|⟨x,hx⟩
    · rw [empty,sum_empty]
      exact hw.1 Ω
    refine le_trans ?_ (supply (key x Ω))
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=T) fun y => pos y (key x Ω))
    apply le_of_eq
    refine sum_congr rfl fun y hy => ?_
    have keys : key y Ω = key x Ω := by
      have agree := (same y (mem_subtype.mp hy)).trans (same x (mem_subtype.mp hx)).symm
      exact congrArg (Sigma.mk Ω) (Subtype.ext agree)
    unfold a
    rw [dif_pos y.property]
    exact congrArg (p y) keys

end MatrixCompletion.Nonadaptive
