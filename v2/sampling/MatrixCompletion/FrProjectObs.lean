import MatrixCompletion.FrProjectRotation
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {R : Equiv.Perm (Fin 4)} {X Y : Mat 4 2} {u v a b : ℝ}
  {s Ω : Sample 4 2} {j : Fin 2}

theorem same_normal (R : Equiv.Perm (Fin 4)) (hX : normal X = X) (hY : normal Y = Y)
    (same' : ∀ j, same R X Y j) : X = Y := by
  choose w hn eq using same'
  have e : X = stretch Y w := by
    ext i j
    obtain ⟨k,rfl⟩ := R.surjective i
    exact eq j k
  exact hX.symm.trans ((congrArg normal e).trans ((normal_stretch Y hn).trans hY))

def factor (X : Mat 4 2) (Ω : Sample 4 2) (j : Fin 2) := (anchor (sampleProj Ω X) j)⁻¹
theorem factor_ne (X : Mat 4 2) (Ω : Sample 4 2) (j : Fin 2) : factor X Ω j ≠ 0 :=
  inv_ne_zero (anchor_ne _ _)

theorem measured (e : obs Ω X = obs Ω Y) {i : Fin 4} (h : (i,j) ∈ Ω) :
    X i j * factor X Ω j = Y i j * factor Y Ω j := by
  simpa only [obs,normal,stretch_apply,sampleProj,if_pos h,factor] using congrFun (congrFun e i) j

private theorem norms (gx : Rot R X u v) (j : Fin 2) (w : ℝ) :
    (X (R 0) j * w)^2 + (X (R 1) j * w)^2 =
      (X (R 2) j * w)^2 + (X (R 3) j * w)^2 := by
  rw [(gx.2 j).1,(gx.2 j).2]
  linear_combination -((X (R 0) j)^2+(X (R 1) j)^2)*w^2*gx.1

def sign (R : Equiv.Perm (Fin 4)) (Ω : Sample 4 2) (j : Fin 2) (X : Mat 4 2) :=
  decide (0 ≤ X (R 3) j * factor X Ω j)

theorem three_same (gx : Rot R X u v) (gy : Rot R Y a b)
    (h0 : (R 0,j) ∈ Ω) (h1 : (R 1,j) ∈ Ω) (h2 : (R 2,j) ∈ Ω)
    (e : obs Ω X = obs Ω Y) (sg : sign R Ω j X = sign R Ω j Y) : same R X Y j := by
  have a0 := measured e h0
  have a1 := measured e h1
  have a2 := measured e h2
  have a3 : X (R 3) j * factor X Ω j = Y (R 3) j * factor Y Ω j := by
    have hx := norms gx j (factor X Ω j)
    rw [a0,a1,a2,norms gy] at hx
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel hx)
    simp only [sign,decide_eq_decide] at sg
    rcases h with h|h
    · exact h.symm
    · rcases le_or_gt 0 (X (R 3) j * factor X Ω j) with hp|hp
      · linarith [sg.mp hp]
      · linarith [lt_of_not_ge (mt sg.mpr hp.not_ge)]
  refine ⟨_,div_ne_zero (factor_ne Y Ω j) (factor_ne X Ω j),fun i => ?_⟩
  rw [← mul_div_assoc,eq_div_iff (factor_ne X Ω j)]
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem same_param (h : same R X Y j) : param R X j = param R Y j := by
  obtain ⟨w,wn,eq⟩ := h
  unfold param
  rw [eq,eq,eq,eq,← add_mul,← add_mul,mul_div_mul_right _ _ wn]

theorem pivot (gx : Rot R X u v) (nz : ∃ i, X i j ≠ 0) :
    X (R 0) j ≠ 0 ∨ X (R 1) j ≠ 0 := by
  by_contra! eq
  obtain ⟨i,hi⟩ := nz
  obtain ⟨l,rfl⟩ := R.surjective i
  apply hi
  fin_cases l
  · exact eq.1
  · exact eq.2
  · exact (gx.2 j).1.trans (by rw [eq.1,eq.2]; ring)
  · exact (gx.2 j).2.trans (by rw [eq.1,eq.2]; ring)

def amount (s : Sample 4 2) (F : Finset (Mat 4 2)) :=
  test (fun Ω => Ω.card = 4) s F

theorem amount_nn (s : Sample 4 2) (F : Finset (Mat 4 2)) :
    0 ≤ amount s F := by
  unfold amount test
  apply sum_nonneg; intro Ω _; split <;> positivity

theorem tiny {F G : Finset (Mat 4 2)} (sub : G ⊆ F)
    {α : Type} [DecidableEq α] (f : Mat 4 2 → α) (code : Mat 4 2 → Bool)
    (size : Ω.card = 4) (hit : meets s Ω)
    (ok : ∀ X ∈ G, ∀ Y ∈ G, obs Ω X = obs Ω Y → code X = code Y → f X = f Y) :
    ((G.image f).card:ℝ) ≤ 2*amount s F := by
  have sub' : G.image (fun X => (code X,obs Ω X)) ⊆ univ ×ˢ F.image (obs Ω) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (sub hx)⟩
  have b := (count_mono G f _ (fun x hx y hy e => ok _ hx _ hy
    (congrArg Prod.snd e) (congrArg Prod.fst e))).trans (card_le_card sub')
  rw [card_product,card_univ,Fintype.card_bool] at b
  have o : ((F.image (obs Ω)).card:ℝ) ≤ amount s F := by
    unfold amount test
    refine le_trans ?_ (single_le_sum (by intro i _; split <;> positivity) (mem_univ Ω))
    rw [if_pos (And.intro size hit)]
  exact le_trans (by exact_mod_cast b) (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))

end
end MatrixCompletion.Nonadaptive.Four
