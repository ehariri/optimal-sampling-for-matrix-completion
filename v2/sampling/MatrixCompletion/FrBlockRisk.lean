import MatrixCompletion.FrBlockFamily
import MatrixCompletion.FrCoverGrid

/-!
# Simultaneous coverage within every hidden rectangle

Use independently shifted amplitude grids on disjoint rank-one blocks.
Any failure of coverage permits an invisible cyclic shift in one block,
which bounds average success there by the reciprocal of the grid size.
-/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section
open Finset Classical

variable {n m r a b L : ℕ} {α δ : ℝ} {w : Weight n m}
    (S : FrBlock n r a) (T : FrBlock m r b)

private abbrev Levels (n m L : ℕ) := (Fin n → Fin L) × (Fin m → Fin L)

private def productGrid (ε : Fin r → ℝ) (x : Fin r → Levels n m L) : Mat n m :=
  ∑ i, fixMatrix (S.sets i) (T.sets i) (ε i) (x i).1 (x i).2

open private missed_coordinate from MatrixCompletion.FixRisk in
private theorem missed [NeZero L] (ha : 0 < a) (hb : 0 < b)
    (ε : Fin r → ℝ) (he : ∀ i, 0 < ε i) (Ω : Sample n m) (bad : ¬S.Covered T Ω) :
    ∃ Q : Fin L → Equiv.Perm (Fin r → Levels n m L),
      (∀ x z, sampleProj Ω (S.productGrid T ε (Q z x)) = sampleProj Ω (S.productGrid T ε x)) ∧
      ∀ x, Function.Injective (fun z => S.productGrid T ε (Q z x)) := by
  obtain ⟨i,miss⟩ := not_forall.mp bad
  have ns : (S.sets i).Nonempty := card_pos.mp (by rwa [S.size])
  have nt : (T.sets i).Nonempty := card_pos.mp (by rwa [T.size])
  obtain ⟨P,obs,inj⟩ := missed_coordinate (L:=L) _ _ ns nt (he i) Ω miss
  let Q (z : Fin L) : Equiv.Perm (Fin r → Levels n m L) :=
    Equiv.piCongrRight (fun j => if j = i then P z else Equiv.refl _)
  let X (j : Fin r) (v : Levels n m L) :=
    fixMatrix (S.sets j) (T.sets j) (ε j) v.1 v.2
  let R (x : Fin r → Levels n m L) := ∑ j ∈ univ.erase i, X j (x j)
  have split (x : Fin r → Levels n m L) :
      S.productGrid T ε x = X i (x i) + R x :=
    (add_sum_erase univ (fun j => X j (x j)) (mem_univ i)).symm
  have part (x) (z) : S.productGrid T ε (Q z x) = X i (P z (x i)) + R x := by
    rw [split]
    have h (j) : Q z x j = (if j = i then P z else Equiv.refl _) (x j) := rfl
    rw [h,if_pos rfl]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [h,if_neg (mem_erase.mp hj).1,Equiv.refl_apply]
  refine ⟨Q,?_,?_⟩
  · intro x z
    rw [part,split]
    have h : sampleProj Ω (X i (P z (x i))) = sampleProj Ω (X i (x i)) := obs _ _
    ext u v
    by_cases huv : (u,v) ∈ Ω
    · simpa only [sampleProj,if_pos huv,Matrix.add_apply,add_left_inj] using
        congrFun (congrFun h u) v
    · simp only [sampleProj,if_neg huv]
  · intro x z t eq
    change S.productGrid T ε (Q z x) = S.productGrid T ε (Q t x) at eq
    rw [part,part] at eq
    exact inj (x i) (add_right_cancel eq)

open private grid_success from MatrixCompletion.FrCoverGrid in
/-- Arbitrary randomized mask laws must cover every active row and
column in its own rectangle with at least the target success probability. -/
theorem coverage (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ α)
    (hs : (n:ℝ) < α*r*a) (ht : (m:ℝ) < α*r*b) (ok : HiddenSolves r α δ w) :
    1-δ ≤ chance w (S.Covered T) := by
  choose ε he adm using fun i => fix_family (S.sets i) (T.sets i)
    (card_pos.mp (by rwa [S.size])) (card_pos.mp (by rwa [T.size]))
    (α:=α*r) (by rwa [S.size]) (by rwa [T.size])
  by_contra! bad
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (sub_pos.mpr bad)
  have good (x : Fin r → Levels n m (l+1)) :
      ∃ D : CompactSVD (S.productGrid T ε x) r, Incoherent D α := by
    apply S.combine T _ hp _ (fun i => adm i (x i).1 (x i).2)
    intro i j k hz
    rcases hz with hj|hk
    · simp [fixMatrix,hj]
    · simp [fixMatrix,hk]
  have bound := grid_success ok (S.Covered T) _ good (S.missed T ha hb ε he)
  rw [Nat.cast_add,Nat.cast_one] at bound
  linarith only [bound,hl]

end
end MatrixCompletion.Nonadaptive.FrBlock
