import MatrixCompletion.FourLawBase

/-! # Repairing a balanced mask on a fixed support

A pair that sees only zeros can be replaced by any pair meeting the support.
Applying the old projective observation to the new one recovers the old image.
-/

namespace MatrixCompletion.Nonadaptive.Four
open Classical Finset Projective

theorem paired_change {n : ℕ} {F : Finset (Mat n 2)} {s : Sample n 2}
    (sup : ∀ X ∈ F, supp X = s) (nz : ∀ j : Fin 2, ∃ i, (i,j) ∈ s)
    {Ω : Sample n 2} (b : Balanced Ω) :
    ((F.image (obs Ω)).card : ℝ) ≤ test Balanced s F := by
  have repair (j : Fin 2) : ∃ A : Finset (Fin n), A.card = 2 ∧
      (∃ i ∈ A, (i,j) ∈ s) ∧ ∀ i, (i,j) ∈ s → (i,j) ∈ Ω → i ∈ A := by
    let B := univ.filter (fun i => (i,j) ∈ Ω)
    have size : B.card = 2 := b j
    by_cases h : ∃ i ∈ B, (i,j) ∈ s
    · exact ⟨B,size,h,fun i _ ho => mem_filter.mpr ⟨mem_univ _,ho⟩⟩
    obtain ⟨i,hi⟩ := nz j
    obtain ⟨A,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ ({i} : Finset (Fin n)))
      ((card_singleton i).le.trans (show (1 : ℕ) ≤ 2 by decide))
      (size.symm.le.trans (card_le_univ B))
    exact ⟨A,sz,⟨i,sub (mem_singleton_self i),hi⟩,
      fun k hk ho => (h ⟨k,mem_filter.mpr ⟨mem_univ _,ho⟩,hk⟩).elim⟩
  choose A size hit keep using repair
  let Γ : Sample n 2 := univ.filter (fun e => e.1 ∈ A e.2)
  have mem (i : Fin n) (j : Fin 2) : (i,j) ∈ Γ ↔ i ∈ A j := by simp [Γ]
  have bg : Balanced Γ := by
    intro j
    rw [show (univ.filter fun i => (i,j) ∈ Γ) = A j by ext; simp [mem]]
    exact size j
  have meet : meets s Γ := by
    intro j
    obtain ⟨i,hi,hs⟩ := hit j
    exact ⟨i,hs,(mem i j).mpr hi⟩
  have recover (X : Mat n 2) (hx : X ∈ F) : obs Ω (obs Γ X) = obs Ω X := by
    rw [show obs Γ X = normal (sampleProj Γ X) by rfl, obs_normal]
    unfold obs
    apply congrArg normal
    apply sample_same.mpr
    rintro ⟨i,j⟩ ho
    change sampleProj Γ X i j = X i j
    by_cases hs : (i,j) ∈ s
    · exact if_pos ((mem i j).mpr (keep j i hs ho))
    have hz : X i j = 0 := by
      by_contra hne
      exact hs ((sup X hx) ▸ mem_supp.mpr hne)
    simp [sampleProj,hz]
  have images := count_mono F (obs Ω) (obs Γ)
    (fun X hx Y hy h => (recover X hx).symm.trans ((congrArg (obs Ω) h).trans (recover Y hy)))
  refine le_trans (Nat.cast_le.mpr images) ?_
  unfold test
  refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
    (mem_univ Γ))
  exact (if_pos (And.intro bg meet)).symm.le

end MatrixCompletion.Nonadaptive.Four
