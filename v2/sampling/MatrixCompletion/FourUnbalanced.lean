import MatrixCompletion.FourMixBase
import MatrixCompletion.FourLawBase

/-! # Unbalanced observations of thickened rank-two families

At most one entry of one column is seen. Its projective data are fixed
by the support, so only the parameter in the opposite column matters.
-/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective

/-- Vary the two mixing parameters independently, then normalize. -/
def thick {n : ℕ} (F : Finset (Mat n 2)) (E : Finset ℝ) :=
  (F ×ˢ Fintype.piFinset (fun _ : Fin 2 => E)).image (fun p => normal (mix p.1 p.2))

variable {n : ℕ} {Ω : Sample n 2}

private theorem unbalanced_short (sz : Ω.card = 4) (no : ¬Balanced Ω) :
    ∃ j : Fin 2, (Ω.filter (fun e => e.2 = j)).card ≤ 1 := by
  have total := card_eq_sum_card_fiberwise (s := Ω) (t := univ) (f := Prod.snd)
    (fun _ _ => mem_univ _)
  rw [Fin.sum_univ_two,sz] at total
  change 4 = (Ω.filter (fun e => e.2 = 0)).card + (Ω.filter (fun e => e.2 = 1)).card at total
  by_contra! big
  apply no
  intro j
  have two : (Ω.filter (fun e => e.2 = j)).card = 2 := by
    have a := big 0
    have b := big 1
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> omega
  refine Eq.trans ?_ two
  symm
  apply card_bij' (fun e _ => e.1) (fun i _ => (i,j))
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,by rw [← (mem_filter.mp he).2]; exact (mem_filter.mp he).1⟩
  · intro e he
    exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intro i _
    rfl
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩

private theorem align_short {X Y : Mat n 2} {j : Fin 2} (same : supp X = supp Y)
    (short : (Ω.filter (fun e => e.2 = j)).card ≤ 1) :
    ∃ u : ℝ, u ≠ 0 ∧ ∀ i, (i,j) ∈ Ω → X i j = Y i j * u := by
  by_cases hit : ∃ i, (i,j) ∈ Ω ∧ X i j ≠ 0
  · obtain ⟨i,hi,hx⟩ := hit
    have hy : Y i j ≠ 0 := mem_supp.mp (by rw [← same]; exact mem_supp.mpr hx)
    refine ⟨_,div_ne_zero hx hy,fun a ha => ?_⟩
    have e : a = i := congrArg Prod.fst (card_le_one.mp short
      (a,j) (mem_filter.mpr ⟨ha,rfl⟩) (i,j) (mem_filter.mpr ⟨hi,rfl⟩))
    rw [e,mul_div_cancel₀ _ hy]
  · push_neg at hit
    refine ⟨1,one_ne_zero,fun i hi => ?_⟩
    have ye : Y i j = 0 := by
      by_contra e
      exact (mem_supp.mp (show (i,j) ∈ supp X by rw [same]; exact mem_supp.mpr e)) (hit i hi)
    rw [ye,hit i hi,zero_mul]

private theorem unbalanced_same {X : Mat n 2} {w v : Fin 2 → ℝ} {j : Fin 2}
    (same : supp (mix X w) = supp (mix X v))
    (short : (Ω.filter (fun e => e.2 = j)).card ≤ 1) (e : w (1-j) = v (1-j)) :
    obs Ω (normal (mix X w)) = obs Ω (normal (mix X v)) := by
  obtain ⟨u,hu,val⟩ := align_short same short
  let a (l : Fin 2) := if l = j then u else 1
  have nz : ∀ l, a l ≠ 0 := by intro l; unfold a; split <;> simp [hu]
  rw [obs_normal,obs_normal,← obs_stretch Ω (mix X v) nz]
  apply congrArg normal
  apply sample_same.mpr
  rintro ⟨i,k⟩ hk
  change mix X w i k = mix X v i k * a k
  by_cases ek : k = j
  · subst k; simpa [a] using val i hk
  · have diff : 1-j ≠ j := by fin_cases j <;> decide
    have l : k = 1-j := by omega
    rw [l]
    simp [a,mix,diff,e]

/-- Unbalanced four-entry masks can distinguish at most one mixing
parameter per original target, including on columns observed only at zero. -/
theorem unbalanced_count {n : ℕ} {F : Finset (Mat n 2)} {E : Finset ℝ} {s : Sample n 2}
    (sup : ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) → supp (mix X w) = s)
    {Ω : Sample n 2} (sz : Ω.card = 4) (no : ¬Balanced Ω) :
    ((thick F E).image (obs Ω)).card ≤ F.card * E.card := by
  obtain ⟨j,short⟩ := unbalanced_short sz no
  let P := F ×ˢ Fintype.piFinset (fun _ : Fin 2 => E)
  let g (p : Mat n 2 × (Fin 2 → ℝ)) := (p.1, p.2 (1-j))
  have sub : P.image g ⊆ F ×ˢ E := by
    intro y hy
    obtain ⟨⟨X,w⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hw⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨hx,Fintype.mem_piFinset.mp hw _⟩
  unfold thick
  rw [image_image,← card_product]
  refine le_trans (count_mono P _ g ?_) (card_le_card sub)
  rintro ⟨X,w⟩ hp ⟨Y,v⟩ hq e
  obtain ⟨hx,hw⟩ := mem_product.mp hp
  obtain ⟨hy,hv⟩ := mem_product.mp hq
  obtain ⟨rfl,ev⟩ := Prod.mk.inj e
  exact unbalanced_same ((sup X hx w (Fintype.mem_piFinset.mp hw)).trans
    (sup X hy v (Fintype.mem_piFinset.mp hv)).symm) short ev

end
end MatrixCompletion.Nonadaptive.Four
