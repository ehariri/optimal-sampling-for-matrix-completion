import MatrixCompletion.FixCoverage
import MatrixCompletion.FixFamily

/-! # Simultaneous coverage is necessary on every support with strict slack

For a grid with L levels per coordinate, a record that misses an active
row or column leaves L distinct matrices indistinguishable. Their average
success is at most 1/L. We can increase L without changing the record law.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m L : ℕ} {α δ : ℝ} {w : Weight n m}

private abbrev Grid (n m L : ℕ) := (Fin n → Fin L) × (Fin m → Fin L)

private def target (S : Finset (Fin n)) (T : Finset (Fin m)) (ε : ℝ)
    (b : Grid n m L) : Mat n m := fixMatrix S T ε b.1 b.2

/-- Each uncovered coordinate can be shifted cyclically, preserving all
revealed values but changing at least one active entry. -/
private theorem missed_coordinate [NeZero L] (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ} (he : 0 < ε)
    (Ω : Sample n m) (h : ¬ CoversActive S T Ω) :
    ∃ P : Fin L → Equiv.Perm (Grid n m L),
      (∀ b a, sampleProj Ω (target S T ε (P a b)) = sampleProj Ω (target S T ε b)) ∧
      ∀ b, Function.Injective (fun a => target S T ε (P a b)) := by
  rw [CoversActive, not_and_or] at h
  push_neg at h
  rcases h with ⟨i,hi,miss⟩ | ⟨j,hj,miss⟩
  · let P (a : Fin L) : Equiv.Perm (Grid n m L) :=
      Equiv.addRight ((fun u => if u = i then a else 0),0)
    refine ⟨P,?_,?_⟩
    · intro b a
      ext u v
      by_cases huv : (u,v) ∈ Ω
      · by_cases hui : u = i
        · subst u
          have hv : v ∉ T := fun hv => miss v hv huv
          simp [sampleProj,target,fixMatrix,hv]
        simp [sampleProj,target,fixMatrix,P,Equiv.addRight,hui]
      simp [sampleProj,huv]
    · obtain ⟨j,hj⟩ := hT
      intro b a a' eq
      have entry := congrFun (congrFun eq i) j
      have key := (fixMatrix_eq_iff S T he hi hj).mp entry
      simp [P,Equiv.addRight] at key
      exact add_left_cancel (Fin.val_injective key)
  · let P (a : Fin L) : Equiv.Perm (Grid n m L) :=
      Equiv.addRight (0,(fun v => if v = j then a else 0))
    refine ⟨P,?_,?_⟩
    · intro b a
      ext u v
      by_cases huv : (u,v) ∈ Ω
      · by_cases hvj : v = j
        · subst v
          have hu : u ∉ S := fun hu => miss u hu huv
          simp [sampleProj,target,fixMatrix,hu]
        simp [sampleProj,target,fixMatrix,P,Equiv.addRight,hvj]
      simp [sampleProj,huv]
    · obtain ⟨i,hi⟩ := hS
      intro b a a' eq
      have entry := congrFun (congrFun eq i) j
      have key := (fixMatrix_eq_iff S T he hi hj).mp entry
      simp [P,Equiv.addRight] at key
      exact add_left_cancel (Fin.val_injective key)

/-- On a missed coordinate at most one unit of success can be shared
among each set of indistinguishable targets. The entire record can
determine the decoding distribution. -/
private theorem shifted_success {ι : Type} [Fintype ι] [NeZero L]
    (F : ι → Mat n m) (P : Fin L → Equiv.Perm ι) (Ω : Sample n m)
    (A : Mat n m → ProbabilityMeasure (Mat n m))
    (obs : ∀ b a, sampleProj Ω (F (P a b)) = sampleProj Ω (F b))
    (inj : ∀ b, Function.Injective (fun a => F (P a b))) :
    (∑ b, (A (sampleProj Ω (F b)) : Measure (Mat n m)).real {F b}) ≤
      (Fintype.card ι : ℝ) * (1 / L) := by
  let success (b : ι) := (A (sampleProj Ω (F b)) : Measure (Mat n m)).real {F b}
  have each (b : ι) : (∑ a, success (P a b)) ≤ 1 := by
    let Q : Measure (Mat n m) := A (sampleProj Ω (F b))
    haveI : IsProbabilityMeasure Q := (A _).prop
    have dis : (↑(univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint
        (fun a => ({F (P a b)} : Set (Mat n m))) := by
      intro a _ a' _ h
      exact Set.disjoint_singleton.mpr ((inj b).ne h)
    simp only [success,obs]
    rw [← measureReal_biUnion_finset (μ := Q) dis (fun _ _ => measurableSet_singleton _)]
    exact measureReal_le_one
  have total := sum_le_sum (s := univ) fun b _ => each b
  rw [sum_comm] at total
  simp only [Equiv.sum_comp _ success, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fin] at total
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (show 0 < (L:ℝ) by exact_mod_cast NeZero.pos L), mul_comm]
  exact total

private theorem grid_success [NeZero L] (ok : HiddenSolves 1 α δ w)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    {ε : ℝ} (he : 0 < ε)
    (good : ∀ b : Grid n m L, ∃ D : CompactSVD (target S T ε b) 1, Incoherent D α) :
    1 - δ ≤ chance w (CoversActive S T) + 1 / L := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  let F : Grid n m L → Mat n m := target S T ε
  let N : ℝ := Fintype.card (Grid n m L)
  let hit (t : β) (b : Grid n m L) :=
    (A t (sampleProj (f t) (F b)) : Measure (Mat n m)).real {F b}
  let g (t : β) : ℝ := (if CoversActive S T (f t) then 1 else 0) + 1 / L
  have each (t : β) : (∑ b, hit t b) ≤ N * g t := by
    by_cases h : CoversActive S T (f t)
    · rw [show g t = 1 + 1/(L:ℝ) by simp [g,h]]
      calc
        _ ≤ ∑ _b : Grid n m L, (1:ℝ) := sum_le_sum fun b _ => measureReal_le_one
        _ = N := by simp [N]
        _ ≤ _ := le_mul_of_one_le_right (by unfold N; positivity)
          (le_add_of_nonneg_right (by positivity))
    obtain ⟨P,obs,inj⟩ := missed_coordinate (L:=L) S T hS hT he (f t) h
    rw [show g t = 1/(L:ℝ) by simp [g,h]]
    exact shifted_success F P (f t) (A t) obs inj
  have input (b : Grid n m L) : 1 - δ ≤ ∑ t, p t * hit t b := by
    obtain ⟨D,hD⟩ := good b
    have h : (∑ t, p t * (1 - hit t b)) ≤ δ := hA _ D hD
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have avg : (∑ t, p t * g t) = chance w (CoversActive S T) + 1 / L := by
    rw [law]
    simp only [g,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,← sum_mul,mass,one_mul]
  have hpN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hpN
  calc
    _ = ∑ _ : Grid n m L, (1 - δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ b, ∑ t, p t * hit t b := sum_le_sum fun b _ => input b
    _ = ∑ t, p t * ∑ b, hit t b := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * (N * g t) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hp t)
    _ = N * (chance w (CoversActive S T) + 1 / L) := by
      rw [← avg, mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- With strict slack on both supports, any valid experiment observes
every active row and every active column simultaneously with probability
at least the required probability of exact recovery. -/
theorem HiddenSolves.covers_active (ok : HiddenSolves 1 α δ w)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (_ha : 1 < α) (hs : (n:ℝ) < α*S.card) (ht : (m:ℝ) < α*T.card) :
    1 - δ ≤ chance w (CoversActive S T) := by
  obtain ⟨ε,he,adm⟩ := fix_family S T hS hT hs ht
  by_contra! bad
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt (sub_pos.mpr bad)
  have bound := grid_success (L:=l+1) ok S T hS hT he (fun b => adm b.1 b.2)
  rw [Nat.cast_add, Nat.cast_one] at bound
  linarith only [bound,hl]

end
end MatrixCompletion.Nonadaptive
