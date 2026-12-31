import MatrixCompletion.FrProjectObs
import MatrixCompletion.FrProjectBad
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {R : Equiv.Perm (Fin 4)} {F G : Finset (Mat 4 2)} {s : Sample 4 2}
  {u v : Mat 4 2 → ℝ}
  (sub : G ⊆ F) (prof : ∀ X ∈ G, supp X = s) (rot : ∀ X ∈ G, Rot R X (u X) (v X))
  (nz : ∀ X ∈ G, ∀ j, ∃ i, X i j ≠ 0)
include sub prof rot nz

theorem three_small {j k : Fin 2} (jk : j ≠ k) {α : Type} [DecidableEq α] (f : Mat 4 2 → α)
    (det : ∀ X ∈ G, ∀ Y ∈ G, same R X Y j → u X = u Y → v X = v Y → f X = f Y) :
    ((G.image f).card:ℝ) ≤ 2 * amount s F := by
  rcases G.eq_empty_or_nonempty with e|⟨Z,hz⟩
  · rw [e,image_empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (amount_nn ..)
  obtain ⟨r,hr⟩ := nz Z hz k
  let Ω : Sample 4 2 := {(R 0,j),(R 1,j),(R 2,j),(r,k)}
  have sz : Ω.card = 4 := by
    simp [Ω,R.injective.eq_iff,jk,show (0:Fin 4) ≠ 2 by decide,show (1:Fin 4) ≠ 2 by decide]
  have cover : meets s Ω := by
    rw [← prof Z hz]
    intro t
    have : t = j ∨ t = k := by omega
    rcases this with rfl|rfl
    · rcases pivot (rot Z hz) (nz Z hz t) with h|h
      · exact ⟨R 0,mem_supp.mpr h,by simp [Ω]⟩
      · exact ⟨R 1,mem_supp.mpr h,by simp [Ω]⟩
    · exact ⟨r,mem_supp.mpr hr,by simp [Ω]⟩
  apply tiny sub f (sign R Ω j) sz cover
  intro X hx Y hy e sg
  have d := three_same (rot X hx) (rot Y hy) (Ω:=Ω) (j:=j)
    (by simp [Ω]) (by simp [Ω]) (by simp [Ω]) e sg
  have eq := rot_unique (rot X hx) (rot Y hy) (nz X hx j) d
  exact det _ hx _ hy d eq.1 eq.2

theorem bad_small {j k : Fin 2} (jk : j ≠ k) (bad : ∀ X ∈ G, ¬regular R X k)
    (np : ∀ X ∈ G, u X ≠ -1) (can : ∀ X ∈ G, normal X = X) :
    (G.card:ℝ) ≤ 2 * amount s F := by
  have cmp (X) (hx : X ∈ G) (Y) (hy : Y ∈ G) (a : same R X Y j)
      (eu : u X = u Y) (ev : v X = v Y) : id X = id Y := by
    have gy := rot Y hy
    rw [← eu,← ev] at gy
    have b := same_bad (rot X hx) gy (np X hx) (nz X hx k) (nz Y hy k)
      ((prof X hx).trans (prof Y hy).symm) (bad X hx) (bad Y hy)
    apply same_normal R (can X hx) (can Y hy)
    intro t
    have : t = j ∨ t = k := by omega
    rcases this with rfl|rfl
    · exact a
    · exact b
  simpa only [image_id] using three_small sub prof rot nz jk id cmp

end
end MatrixCompletion.Nonadaptive.Four
