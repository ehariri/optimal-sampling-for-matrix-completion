import MatrixCompletion.HigherDetMask

/-! # Rotating two equal-energy, orthogonal rows on an unobserved rectangle -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r g h : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}

def turn (U : Mat n r) (i j : Fin n) (t : ℝ) : Mat n r := fun k l =>
  if k = i then √(1-t^2) * U i l + t * U j l
  else if k = j then √(1-t^2) * U j l - t * U i l
  else U k l

theorem turn_gram (U : Mat n r) {i j : Fin n} (ne : i ≠ j)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (turn U i j t).transpose * (turn U i j t) = U.transpose * U := by
  have hc : (√(1-t^2))^2 = 1-t^2 := Real.sq_sqrt (by nlinarith [ht.1,ht.2])
  ext a b
  let diff (k : Fin n) := turn U i j t k a * turn U i j t k b - U k a * U k b
  have hs : ∑ k ∈ ({i,j} : Finset (Fin n)), diff k = ∑ k, diff k := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [diff,turn,hk.1,hk.2]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← hs, sum_pair ne]
  simp only [diff,turn, if_true, ne.symm, if_false]
  linear_combination (U i a * U i b + U j a * U j b) * hc

theorem turn_energy (U : Mat n r) {i j : Fin n} (ne : i ≠ j)
    (same : energy U i = energy U j) (disj : ∀ l, U i l * U j l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (k : Fin n) :
    energy (turn U i j t) k = energy U k := by
  have hc : (√(1-t^2))^2 = 1-t^2 := Real.sq_sqrt (by nlinarith [ht.1,ht.2])
  by_cases ki : k = i
  · subst k
    calc
      _ = ∑ l, ((1-t^2) * (U i l)^2 + t^2 * (U j l)^2) := by
        apply sum_congr rfl
        intro l _
        simp only [turn,if_true]
        linear_combination (U i l)^2 * hc + 2 * √(1-t^2) * t * disj l
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← energy, ← energy, same]; ring
  by_cases kj : k = j
  · subst k
    calc
      _ = ∑ l, ((1-t^2) * (U j l)^2 + t^2 * (U i l)^2) := by
        apply sum_congr rfl
        intro l _
        simp only [turn,ne.symm,if_false,if_true]
        linear_combination (U j l)^2 * hc - 2 * √(1-t^2) * t * disj l
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← energy, ← energy, same]; ring
  simp [energy,turn,ki,kj]

/-- The rotations give an injective family with identical observations. -/
theorem family (hr : 2 ≤ r) (hg : 0 < g) (hh : 0 < h)
    (cs : S.card = r*g) (ct : T.card = r*h)
    (Ω : Sample n m)
    (two : ∃ L ⊆ S, 2 ≤ L.card ∧ ∀ i ∈ L, 2*(observed Ω {i}).card + 2*h ≤ T.card) :
    ∃ F : ℝ → Mat n m, Function.Injective F ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ P : CompactSVD (F t) r,
        scores P = (rowScores S g,rowScores T h)) ∧
      ∀ t, sampleProj Ω (F t) = sampleProj Ω (F 0) := by
  obtain ⟨L,sub,many,light⟩ := two
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  let z : Fin g := ⟨0,hg⟩
  have ab : a ≠ b := by simp [a,b]
  obtain ⟨u,hu⟩ := place cs {(a,z),(b,z)} L sub (by simpa [ab] using many)
  let i := (u (a,z)).val
  let j := (u (b,z)).val
  have ne : i ≠ j := fun eq =>
    ab (congrArg Prod.fst (u.injective (Subtype.ext eq)))
  obtain ⟨v,hv⟩ := hide ct Ω i j a b ab
    (light i (hu (a,z) (by simp))) (light j (hu (b,z) (by simp)))
  let U := base u
  let V := base v
  have first (l) : U i l = if a = l then √(1/(g:ℝ)) else 0 := base_at u (a,z) l
  have second (l) : U j l = if b = l then √(1/(g:ℝ)) else 0 := base_at u (b,z) l
  have disj (l) : U i l * U j l = 0 := by
    by_cases e : a = l
    · subst l; simp [second,ab.symm]
    simp [first,e]
  have eq : energy U i = energy U j := by
    rw [base_energy,base_energy]
    simp [rowScores,i,j,(u (a,z)).property,(u (b,z)).property]
  let F : ℝ → Mat n m := fun t => turn U i j t * V.transpose
  have gv : V.transpose * V = 1 := base_gram v hh
  refine ⟨F,?_,?_,?_⟩
  · intro s t he
    have recover (w) : F w * V = turn U i j w := by
      unfold F
      rw [Matrix.mul_assoc,gv,Matrix.mul_one]
    have hi := (recover s).symm.trans ((congrArg (fun X => X * V) he).trans (recover t))
    have test := congrFun (congrFun hi i) b
    have pos : 0 < √(1/(g:ℝ)) := by positivity
    apply mul_right_cancel₀ pos.ne'
    simpa [turn,first,second,ab] using test
  · intro t ht
    let P : CompactSVD (F t) r :=
      ⟨turn U i j t,V,fun _ => 1,(turn_gram U ne ht).trans (base_gram u hg),
       gv,fun _ => one_pos,by simp [F]⟩
    refine ⟨P,Prod.ext ?_ ?_⟩
    · funext k
      exact (turn_energy U ne eq disj ht k).trans (base_energy u k)
    · funext k
      exact base_energy v k
  · intro t
    ext k c
    by_cases he : (k,c) ∈ Ω
    · simp only [sampleProj,he,if_true,F,Matrix.mul_apply,Matrix.transpose_apply]
      apply sum_congr rfl
      intro l _
      by_cases e : k = i ∨ k = j
      · obtain ⟨h1,h2⟩ := hv c (by rcases e with rfl|rfl <;> simp [he])
        by_cases hl : a = l ∨ b = l
        · rcases hl with rfl|rfl <;> simp [V,h1,h2]
        push_neg at hl
        simp [turn,first,second,hl.1,hl.2]
      push_neg at e
      simp [turn,e.1,e.2]
    simp [sampleProj,he]

end
end MatrixCompletion.Nonadaptive.HigherDet
