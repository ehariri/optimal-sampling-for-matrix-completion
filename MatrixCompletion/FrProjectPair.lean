import MatrixCompletion.FrProjectChart
import MatrixCompletion.FrProjectObs

/-! # Paired ratios from four observed positions -/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Projective

variable {R : Equiv.Perm (Fin 4)} {G F : Finset (Mat 4 2)} {s : Sample 4 2}
  {u v : Mat 4 2 → ℝ}

private theorem ratio_read {X : Mat 4 2} {j : Fin 2} {a b : ℝ}
    (g : Rot R X a b) (np : a ≠ -1) (h : regular R X j)
    (i l : Fin 4) (Ω : Sample 4 2) :
    ratio i l (b/(1+a)) (param R X j) =
      (X (R i) j * factor X Ω j) / (X (R l) j * factor X Ω j) := by
  rw [mul_div_mul_right _ _ (factor_ne _ _ _)]
  rw [chart_dir g np h i,chart_dir g np h l,mul_div_mul_right _ _
    (div_ne_zero h.2 (by norm_num : (2:ℝ) ≠ 0))]
  rfl

/-- Entry ratios are invariant under the two independent normalizations
performed on the revealed columns. -/
theorem pair_small (sub : G ⊆ F) (prof : ∀ X ∈ G, supp X = s)
    (rot : ∀ X ∈ G, Rot R X (u X) (v X)) (np : ∀ X ∈ G, u X ≠ -1)
    (good : ∀ X ∈ G, ∀ j, regular R X j)
    (i j a b : Fin 4) (ij : i < j) (ab : a < b) :
    ((G.image (fun X => pairs i j a b (triple R X (u X) (v X)))).card : ℝ) ≤ 2 * amount s F := by
  rcases G.eq_empty_or_nonempty with empty|⟨Z,hZ⟩
  · simpa only [empty,image_empty,card_empty,Nat.cast_zero] using
      (show 0 ≤ 2*amount s F from mul_nonneg (by norm_num) (amount_nn _ _))
  let Ω : Sample 4 2 := {(R i,0),(R j,0),(R a,1),(R b,1)}
  have size : Ω.card = 4 := by
    have h₁ := R.injective.ne ij.ne
    have h₂ := R.injective.ne ab.ne
    simp [Ω,card_insert_of_notMem,h₁,h₂]
  have hit : meets s Ω := by
    rw [← prof Z hZ]
    intro z
    fin_cases z
    · exact ⟨R i,mem_supp.mpr ((good Z hZ 0).1 i), by simp [Ω]⟩
    · exact ⟨R a,mem_supp.mpr ((good Z hZ 1).1 a), by simp [Ω]⟩
  refine tiny sub _ (fun _ => false) size hit ?_
  intro X hX Y hY eq _
  have read (W) (hW : W ∈ G) {z : Fin 2} := ratio_read (j:=z) (rot W hW) (np W hW)
  refine Prod.ext ?_ ?_
  · change ratio i j (v X/(1+u X)) (param R X 0) = ratio i j (v Y/(1+u Y)) (param R Y 0)
    rw [read X hX (good X hX _) i j Ω, read Y hY (good Y hY _) i j Ω,
      measured eq (show (R i,0) ∈ Ω by simp [Ω]), measured eq (show (R j,0) ∈ Ω by simp [Ω])]
  · change ratio a b (v X/(1+u X)) (param R X 1) = ratio a b (v Y/(1+u Y)) (param R Y 1)
    rw [read X hX (good X hX _) a b Ω, read Y hY (good Y hY _) a b Ω,
      measured eq (show (R a,1) ∈ Ω by simp [Ω]), measured eq (show (R b,1) ∈ Ω by simp [Ω])]

/-- The triple determines both columns up to their independent scales.
Canonical normalization fixes those scales. -/
theorem triple_inj (rot : ∀ X ∈ G, Rot R X (u X) (v X)) (np : ∀ X ∈ G, u X ≠ -1)
    (good : ∀ X ∈ G, ∀ j, regular R X j) (can : ∀ X ∈ G, normal X = X) :
    Set.InjOn (fun X => triple R X (u X) (v X)) (G : Set _) := by
  intro X hX Y hY eq
  simp only [triple,Prod.mk.injEq] at eq
  apply same_normal R (can X hX) (can Y hY)
  intro j
  have par : param R X j = param R Y j := by
    fin_cases j
    · exact eq.2.1
    · exact eq.2.2
  let scale (W : Mat 4 2) := (W (R 1) j + W (R 3) j)/2
  have hn (W) (hW : W ∈ G) : scale W ≠ 0 := div_ne_zero (good W hW j).2 (by norm_num)
  refine ⟨scale X / scale Y,div_ne_zero (hn X hX) (hn Y hY),fun i => ?_⟩
  have e := chart_dir (rot X hX) (np X hX) (good X hX j) i
  rw [eq.1,par] at e
  rw [← mul_div_assoc,eq_div_iff (hn Y hY),e,chart_dir (rot Y hY) (np Y hY) (good Y hY j) i]
  exact mul_right_comm _ _ _

end
end MatrixCompletion.Nonadaptive.Four
