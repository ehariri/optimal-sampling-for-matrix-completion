import MatrixCompletion.FrProjectScale

/-! # Thresholding multiplicities of projective columns -/

namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset Leverage
variable {n r : ℕ}

private def lifts (F : Finset (Mat n r)) (X : Mat n r) :=
  F.filter fun Y => normal Y = X

private def layer (F : Finset (Mat n r)) (i : ℕ) :=
  (F.image normal).filter (fun X => i < (lifts F X).card)

private theorem sum_layers (F : Finset (Mat n r)) {N : ℕ} (hn : F.card ≤ N) :
    ∑ i ∈ range N, ((layer F i).card : ℝ) = F.card := by
  rw [← Nat.cast_sum]
  congr 1
  have count (X : Mat n r) : #((range N).filter (fun i => i < (lifts F X).card)) =
      (lifts F X).card := by
    have sub : (lifts F X).card ≤ N := (card_filter_le _ _).trans hn
    have e : (range N).filter (fun i => i < (lifts F X).card) = range (lifts F X).card := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [e,card_range]
  simp only [layer,card_filter]
  rw [sum_comm]
  simp only [← card_filter,count]
  unfold lifts
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg card (filter_true_of_mem (fun X (h : X ∈ F) => mem_image_of_mem normal h))

private theorem layer_obs (F : Finset (Mat n r)) {s Ω : Sample n r}
    (support : ∀ X ∈ F, supp X = s) (hit : meets s Ω) (i : ℕ) :
    (layer F i).image (obs Ω) ⊆ layer (F.image (sampleProj Ω)) i := by
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hmem,hsize⟩ := mem_filter.mp hx
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp hmem
  rw [obs_normal]
  refine mem_filter.mpr ⟨mem_image_of_mem normal (mem_image_of_mem _ hz),hsize.trans_le ?_⟩
  apply card_le_card_of_injOn (sampleProj Ω)
  · intro W hw
    obtain ⟨h,e⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_image_of_mem _ h,?_⟩
    exact (obs_normal Ω W).symm.trans (by rw [e,obs_normal])
  · intro W hw V hv eq
    obtain ⟨h,e⟩ := mem_filter.mp hw
    have he : meets (supp W) Ω := by rwa [support W h]
    exact lifts_unique he (e.trans (mem_filter.mp hv).2.symm) eq

private theorem test_layers (F : Finset (Mat n r)) (p : Sample n r → Prop)
    {s : Sample n r} (support : ∀ X ∈ F, supp X = s) :
    ∑ i ∈ range F.card, test p s (layer F i) ≤ raw p F := by
  unfold test raw
  rw [sum_comm]
  apply sum_le_sum
  intro Ω _
  by_cases hp : p Ω
  · by_cases h : meets s Ω
    · simp only [if_pos (And.intro hp h),if_pos hp]
      rw [← sum_layers (F.image (sampleProj Ω)) (N:=F.card) card_image_le]
      exact sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card (layer_obs _ support h i))
    · simp [h,hp]
  · simp [hp]

/-- Passing to normalized representatives does not create new vanishing
ratios, even when distinct targets have the same directions. -/
theorem raw_of_proj {p : Sample n r → Prop} {profiles : Scores n r → Prop} {c : ℝ}
    (bound : ProjBound p profiles c) :
    RawBound p profiles (c / Fintype.card (Sample n r)) := by
  intro z hz F good
  have part (s : Sample n r) : c * (F.filter (fun X => supp X = s)).card ≤ raw p F := by
    let G := F.filter (fun X => supp X = s)
    have hs : ∀ X ∈ G, supp X = s := fun _ h => (mem_filter.mp h).2
    have aux (i : ℕ) : c * (layer G i).card ≤ test p s (layer G i) := by
      have prep (Y : Mat n r) (hy : Y ∈ layer G i) :
          (∃ T : CompactSVD Y r, scores T = z) ∧ supp Y = s ∧ normal Y = Y := by
        obtain ⟨X,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
        obtain ⟨S,eq⟩ := good X (mem_filter.mp hx).1
        obtain ⟨T,et⟩ := normal_profile S
        exact ⟨⟨T,et.trans eq⟩,(normal_supp X).trans (hs X hx),normal_normal _⟩
      exact bound z hz s _ (fun Y h => (prep Y h).1) (fun Y h => (prep Y h).2.1)
        (fun Y h => (prep Y h).2.2)
    have b := sum_le_sum (s:=range G.card) (fun i _ => aux i)
    rw [← mul_sum,sum_layers G le_rfl] at b
    refine b.trans ((test_layers G p hs).trans ?_)
    unfold raw
    apply sum_le_sum
    intro Ω _
    split
    · exact Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset _ _)))
    · exact le_rfl
  have b := sum_le_sum (s:=univ) (fun s _ => part s)
  rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at b
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  simpa only [mem_univ,filter_true,card_univ] using b

end
end MatrixCompletion.Nonadaptive.Projective
