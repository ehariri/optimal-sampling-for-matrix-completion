import MatrixCompletion.FrProjectThree
import MatrixCompletion.FrProjectPole
import MatrixCompletion.FrProjectPair
import MatrixCompletion.FrFlat

/-! # Necessity of the 38 simultaneous small images on the flat profile -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective

private def Probe (K : ℝ) : Prop := ∃ T : Finset Triple, T.Nonempty ∧
    (∀ a ∈ T, valid a.1 a.2.1 a.2.2) ∧
    K * (T.image leftDir).card < T.card ∧ K * (T.image rightDir).card < T.card ∧
    ∀ i j u v, i < j → u < v → True →
      K * (T.image (pairs i j u v)).card < T.card

variable {K : ℝ} {R : Equiv.Perm (Fin 4)} {G F : Finset (Mat 4 2)} {s : Sample 4 2}
  {u v : Mat 4 2 → ℝ}

private theorem canonical_small (kp : 0 < K) (no : ¬ Probe K)
    (sub : G ⊆ F) (prof : ∀ X ∈ G, supp X = s)
    (rot : ∀ X ∈ G, Rot R X (u X) (v X)) (np : ∀ X ∈ G, u X ≠ -1)
    (good : ∀ X ∈ G, ∀ j, regular R X j)
    (can : ∀ X ∈ G, normal X = X) (sv : InProfile 2 (flat 4 2 2) G) :
    (G.card:ℝ) ≤ K * (2 * amount s F) := by
  by_contra! large
  have gp : 0 < (G.card:ℝ) :=
    lt_of_le_of_lt (mul_nonneg kp.le (mul_nonneg (by norm_num) (amount_nn ..))) large
  let f (X : Mat 4 2) := triple R X (u X) (v X)
  have size : (G.image f).card = G.card := card_image_of_injOn (triple_inj rot np good can)
  have nz (X) (hx : X ∈ G) := col_nonzero (sv X hx).choose
  apply no
  refine ⟨G.image f,card_pos.mp (by rw [size]; exact Nat.cast_pos.mp gp),?_,?_⟩
  · intro a ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact chart_valid (rot X hx) (np X hx) (good X hx) (sv X hx).choose
  rw [size,image_image,image_image]
  refine ⟨?_,?_,?_⟩
  · apply lt_of_le_of_lt _ large
    apply mul_le_mul_of_nonneg_left _ kp.le
    refine three_small sub prof rot nz (show (0:Fin 2) ≠ 1 by decide) _ ?_
    intro X hx Y hy h eu ev
    simp only [Function.comp_apply,leftDir,f,triple,eu,ev,same_param h]
  · apply lt_of_le_of_lt _ large
    apply mul_le_mul_of_nonneg_left _ kp.le
    refine three_small sub prof rot nz (show (1:Fin 2) ≠ 0 by decide) _ ?_
    intro X hx Y hy h eu ev
    simp only [Function.comp_apply,rightDir,f,triple,eu,ev,same_param h]
  · intro i j a b ij ab _
    rw [image_image]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pair_small sub prof rot np good _ _ _ _ ij ab) kp.le) large

private theorem sector_small (kp : 0 < K) (no : ¬ Probe K)
    (sub : G ⊆ F) (prof : ∀ X ∈ F, supp X = s)
    (rot : ∀ X ∈ G, Rot R X (u X) (v X)) (can : ∀ X ∈ F, normal X = X)
    (sv : InProfile 2 (flat 4 2 2) F) :
    (G.card:ℝ) ≤ (6+2*K) * amount s F := by
  let P := G.filter (fun X => u X = -1)
  let B (k : Fin 2) := G.filter (fun X => u X ≠ -1 ∧ ¬regular R X k)
  let A := G.filter (fun X => u X ≠ -1 ∧ ∀ j, regular R X j)
  have nz (X) (hx : X ∈ F) := col_nonzero (sv X hx).choose
  have p : (P.card:ℝ) ≤ 2 * amount s F := by
    have pg : P ⊆ G := filter_subset _ _
    have pf := pg.trans sub
    exact pole_small pf (fun X h => prof X (pf h)) (fun X h => rot X (pg h))
      (fun _ h => (mem_filter.mp h).2) (fun X h => nz X (pf h)) (fun X h => can X (pf h))
  have d (k j : Fin 2) (jk : j ≠ k) : ((B k).card:ℝ) ≤ 2*amount s F := by
    have bg : B k ⊆ G := filter_subset _ _
    have bf := bg.trans sub
    exact bad_small bf (fun X h => prof X (bf h)) (fun X h => rot X (bg h))
      (fun X h => nz X (bf h)) jk (fun _ h => (mem_filter.mp h).2.2)
      (fun _ h => (mem_filter.mp h).2.1) (fun X h => can X (bf h))
  have a : (A.card:ℝ) ≤ K * (2*amount s F) := by
    have ag : A ⊆ G := filter_subset _ _
    have af := ag.trans sub
    exact canonical_small kp no af (fun X h => prof X (af h)) (fun X h => rot X (ag h))
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
      (fun X h => can X (af h)) (fun X h => sv X (af h))
  have cover : G ⊆ P ∪ B 0 ∪ B 1 ∪ A := by
    intro X hx
    simp only [P,B,A,mem_filter,mem_union,hx,true_and,Fin.forall_fin_two]
    tauto
  have le : G.card ≤ P.card + (B 0).card + (B 1).card + A.card := by
    have h₁ := card_union_le P (B 0)
    have h₂ := card_union_le (P ∪ B 0) (B 1)
    have h₃ := (card_le_card cover).trans (card_union_le _ _)
    omega
  have le' : (G.card:ℝ) ≤ P.card + (B 0).card + (B 1).card + (A.card:ℝ) := by
    exact_mod_cast le
  linarith only [le',p,d 0 1 (by decide),d 1 0 (by decide),a]

private theorem proj_of_large (kp : 0 < K) (no : ¬ Probe K) :
    ∃ c : ℝ, 0 < c ∧ ProjBound (fun Ω : Sample 4 2 => Ω.card = 4) (Eq (flat 4 2 2)) c := by
  let M := Fintype.card (Equiv.Perm (Fin 4))
  have mp : 0 < M := Fintype.card_pos
  refine ⟨1 / (M * (6+2*K)),by positivity,?_⟩
  intro z hz s F good prof can
  subst z
  have geom (X) (hx : X ∈ F) : ∃ R u v, Rot R X u v := by
    obtain ⟨S,hs⟩ := good X hx
    apply fr_flat S
    intro i
    have e := congrFun (congrArg Prod.fst hs) i
    change lev S.U i = (2:ℝ) / 4 at e
    change lev S.U i = _
    rw [e]
    norm_num
  choose! R u v h using geom
  have sect (Q : Equiv.Perm (Fin 4)) :
      ((F.filter (fun X => R X = Q)).card : ℝ) ≤ (6+2*K)*amount s F := by
    apply sector_small (u:=u) (v:=v) (R:=Q) kp no (filter_subset ..) prof _ can good
    intro X hx
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    rw [← e]
    exact h _ mem
  have b := sum_le_sum (s:=univ) (fun Q _ => sect Q)
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at b
  simp only [mem_univ,filter_true,card_univ] at b
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀' (by positivity),mul_assoc]
  exact b

/-- On the flat profile, failure of the four-entry projection test is
equivalent to simultaneous vanishing of the relative sizes of all
38 images. The statement concerns only this profile. -/
theorem flat_iff_sparse :
    (¬ ∃ c : ℝ, 0 < c ∧ RawBound (fun Ω : Sample 4 2 => Ω.card = 4) (Eq (flat 4 2 2)) c)
      ↔ Sparse (fun _ _ => True) := by
  rw [projective_reduction]
  constructor
  · intro no K kp
    change Probe K
    exact of_not_not fun h => no (proj_of_large kp h)
  · rintro sparse ⟨c,hc,bound⟩
    exact sparse_obstruction (Equiv.refl _) (Equiv.refl _)
      (fun _ hp => ⟨hp,fun _ _ _ _ => trivial⟩) sparse rfl hc bound

end
end MatrixCompletion.Nonadaptive.Four
