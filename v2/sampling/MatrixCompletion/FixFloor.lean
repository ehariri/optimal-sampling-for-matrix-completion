import MatrixCompletion.FixFamily
import MatrixCompletion.DeltaRisk

/-! # The number of observations required for any positive success

On full support each of the factors can vary in a small interval when
the incoherence bound exceeds one. Anchor one row and use an exponential
grid so that a product of two factors takes only linearly many values.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

open private marginal_sum from MatrixCompletion.DeltaRisk in
/-- A finite family of admissible targets needs at least its size times
the success probability in distinct observations, averaged over masks. -/
theorem HiddenSolves.image_bound {n m r : ℕ} {α δ : ℝ} {w : Weight n m}
    {ι : Type} [Fintype ι] (ok : HiddenSolves r α δ w) (F : ι → Mat n m)
    (good : ∀ i, ∃ S : CompactSVD (F i) r, Incoherent S α)
    (inj : Function.Injective F) :
    (Fintype.card ι : ℝ) * (1-δ) ≤
      ∑ Ω, w Ω * ((univ.image (fun i => sampleProj Ω (F i))).card : ℝ) := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  let obs (Ω : Sample n m) (i : ι) := sampleProj Ω (F i)
  let Y (Ω : Sample n m) := univ.image (obs Ω)
  let hit (t : β) (i : ι) :=
    (A t (obs (f t) i) : Measure (Mat n m)).real {F i}
  have input (i : ι) : 1-δ ≤ ∑ t, p t * hit t i := by
    obtain ⟨S,hS⟩ := good i
    have h : (∑ t, p t * (1-hit t i)) ≤ δ := hA _ S hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have count (t : β) : ∑ i, hit t i ≤ ((Y (f t)).card : ℝ) := by
    let Q (y : Mat n m) : Measure (Mat n m) := A t y
    have one (y : Mat n m) : (∑ i, (Q y).real {F i}) ≤ 1 := by
      haveI : IsProbabilityMeasure (Q y) := (A t y).prop
      have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint
          (fun i => ({F i} : Set (Mat n m))) := by
        intro i _ j _ hij
        exact Set.disjoint_singleton.mpr (inj.ne hij)
      rw [← measureReal_biUnion_finset (μ := Q y) dis (fun _ _ => measurableSet_singleton _)]
      exact measureReal_le_one
    calc
      _ ≤ ∑ i, ∑ y ∈ Y (f t), (Q y).real {F i} := by
        refine sum_le_sum fun i _ => ?_
        exact single_le_sum (f := fun y => (Q y).real {F i}) (fun _ _ => measureReal_nonneg)
          (mem_image_of_mem (obs (f t)) (mem_univ i))
      _ = ∑ y ∈ Y (f t), ∑ i, (Q y).real {F i} := sum_comm
      _ ≤ ∑ _ ∈ Y (f t), (1 : ℝ) := sum_le_sum fun y _ => one y
      _ = _ := by simp
  calc
    _ = ∑ _ : ι, (1-δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ i, ∑ t, p t * hit t i := sum_le_sum fun i _ => input i
    _ = ∑ t, p t * ∑ i, hit t i := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * ((Y (f t)).card : ℝ) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (count t) (hp t)
    _ = _ := marginal_sum f p law (fun Ω => ((Y Ω).card : ℝ))

namespace FixGrid
variable {n m L : ℕ}

private abbrev Points (n m L : ℕ) := (Fin n → Fin L) × (Fin m → Fin L)

private def input [NeZero L] (ε : ℝ) (u : Points n m L) : Mat (n+1) m :=
  fixMatrix univ univ ε (Fin.cons (α := fun _ => Fin L) 0 u.1) u.2

private theorem unique [NeZero L] {ε : ℝ} (he : 0 < ε) (hm : 0 < m) :
    Function.Injective (input (n := n) (m := m) (L := L) ε) := by
  intro u v eq
  have col : u.2 = v.2 := by
    funext j
    have entry := congrFun (congrFun eq 0) j
    have key := (fixMatrix_eq_iff univ univ he (mem_univ _) (mem_univ _)).mp entry
    exact Fin.val_injective (by simpa only [Fin.cons_zero,Nat.add_left_cancel_iff] using key)
  refine Prod.ext ?_ col
  funext i
  let j : Fin m := ⟨0,hm⟩
  have entry := congrFun (congrFun eq i.succ) j
  have key := (fixMatrix_eq_iff univ univ he (mem_univ _) (mem_univ _)).mp entry
  exact Fin.val_injective (by simpa only [Fin.cons_succ,col,Nat.add_right_cancel_iff] using key)

private theorem observations [NeZero L] (ε : ℝ) (Ω : Sample (n+1) m) :
    (univ.image (fun u : Points n m L => sampleProj Ω (input ε u))).card ≤
      (2*L)^Ω.card := by
  let decode (z : ↥Ω → Fin (2*L)) : Mat (n+1) m := fun i j =>
    if h : (i,j) ∈ Ω then Real.exp (ε * (z ⟨(i,j),h⟩).val / L) else 0
  have count : (univ : Finset (↥Ω → Fin (2*L))).card = (2*L)^Ω.card := by simp
  rw [← count]
  apply card_le_card_of_surjOn decode
  rintro X hX
  obtain ⟨u,_,rfl⟩ := mem_image.mp hX
  let x := Fin.cons (α := fun _ => Fin L) 0 u.1
  let z (e : ↥Ω) : Fin (2*L) :=
    ⟨(x e.val.1).val + (u.2 e.val.2).val, by omega⟩
  refine ⟨z,mem_univ _,?_⟩
  ext i j
  by_cases h : (i,j) ∈ Ω <;> simp [decode,sampleProj,h,z,x,input,fixMatrix]

private theorem count {k : ℕ} {α δ : ℝ} {w : Weight (n+1) m}
    (hm : 0 < m) (ha : 1 < α) (hw : IsLaw w) (fix : Fixed w k)
    (ok : HiddenSolves 1 α δ w) (L : ℕ) [NeZero L] :
    (L:ℝ)^(n+m) * (1-δ) ≤ (2*L:ℝ)^k := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ε,he,good⟩ := fix_family (univ : Finset (Fin (n+1))) (univ : Finset (Fin m))
    univ_nonempty univ_nonempty
    (by simpa using lt_mul_of_one_lt_left (show (0:ℝ) < ↑(n+1:ℕ) by positivity) ha)
    (by simpa using lt_mul_of_one_lt_left (show (0:ℝ) < m by positivity) ha)
  have h := ok.image_bound (input (L := L) ε) (fun u => good _ u.2) (unique he hm)
  have card : Fintype.card (Points n m L) = L^(n+m) := by simp [Points,pow_add]
  rw [card,Nat.cast_pow] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ Ω, w Ω * (2*L:ℝ)^k := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases ne : w Ω = 0
      · simp [ne]
      refine mul_le_mul_of_nonneg_left ?_ (hw.1 Ω)
      rw [← fix Ω ne]
      exact_mod_cast observations (L := L) ε Ω
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

end FixGrid

/-- Any fixed-size experiment with positive uniform success under strict
incoherence slack needs at least one observation per free factor. -/
theorem fix_floor {n m : ℕ} {α δ b : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 < α) (hu : δ < 1) (h : BlindFeasible .fixed n m 1 α δ b) :
    (↑(n+m-1 : ℕ) : ℝ) ≤ b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,w,hw,fix,bound,ok⟩ := h
    rw [fixed_cost hw fix] at bound
    rw [show n.succ + m - 1 = n+m by omega]
    refine le_trans (Nat.cast_le.mpr ?_) bound
    by_contra! lt
    have pos : 0 < 1-δ := sub_pos.mpr hu
    obtain ⟨L,hL⟩ := exists_nat_gt ((2:ℝ)^k/(1-δ))
    have pL : 0 < (L:ℝ) := lt_trans (by positivity) hL
    haveI : NeZero L := ⟨(Nat.cast_pos.mp pL).ne'⟩
    have count := FixGrid.count hm ha hw fix ok L
    have power := pow_le_pow_right₀ (show (1:ℝ) ≤ L by exact_mod_cast (Nat.cast_pos.mp pL : 1 ≤ L))
      (show k+1 ≤ n+m from lt)
    have neg := mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).mp hL) (pow_pos pL k)
    rw [pow_succ] at power
    rw [mul_pow] at count
    linarith only [neg,count,mul_le_mul_of_nonneg_right power pos.le]

end
end MatrixCompletion.Nonadaptive
