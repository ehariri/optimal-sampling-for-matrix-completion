import MatrixCompletion.HigherEntryBudget
import MatrixCompletion.GridSquare

/-! # Repeated draws on a symmetric coordinate core

A binary symmetric positive definite grid supplies independently flippable
upper-triangular coordinates. The observation sets of the flips are disjoint,
even though one flip may change both entries of a symmetric pair.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax Grid

variable {n m r k : ℕ} {δ : ℝ}

private def bitFlip {ι : Type} (i : ι) : Equiv.Perm (ι → Fin 2) :=
  let f := fun (x : ι → Fin 2) j => if j = i then Fin.rev (x j) else x j
  have inv : Function.Involutive f := by
    intro x
    funext j
    by_cases h : j = i <;> simp [f,h]
  ⟨f,f,inv,inv⟩

open private core core_sym core_inj pad_score pad_gram orderPair from MatrixCompletion.GridSquare in
theorem higher_core_bits (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ F : PairedInputs n m, r*r ≤ 2*F.k ∧
      ∃ z : Scores n m, ∀ a, ∃ S : CompactSVD (F.matrix a) r, scores S = z := by
  have hrn := hrm.trans hmn
  obtain ⟨t,_,spec⟩ := shift (core (r := r) (B := 2)) core_sym
  let M (x : Upper r → Fin 2) := core x + t • (1 : Mat r r)
  let X (x : Upper r → Fin 2) := coord hrn * M x * (coord hrm).transpose
  let z : Scores n m := (fun i => ∑ j, (coord hrn i j)^2, fun i => ∑ j, (coord hrm i j)^2)
  have inj : Function.Injective X := by
    intro x y h
    apply core_inj
    apply add_right_cancel (b := t • (1 : Mat r r))
    ext i j
    simpa only [X,coord_right,coord_left,M] using
      congrFun (congrFun h (Fin.castLE hrn i)) (Fin.castLE hrm j)
  let e := (Fintype.equivFin (Upper r)).symm
  let cells (i : Fin (Fintype.card (Upper r))) : Sample n m :=
    univ.filter fun p => ∃ a b : Fin r, p = (Fin.castLE hrn a, Fin.castLE hrm b) ∧
      orderPair a b = e i
  have ne (i) (x : Upper r → Fin 2) : X x ≠ X (bitFlip (e i) x) := by
    intro eq
    have neq : ∀ j : Fin 2, j ≠ Fin.rev j := by decide
    apply neq (x (e i))
    simpa [bitFlip] using congrFun (inj eq) (e i)
  have same (i) (x : Upper r → Fin 2) : ∀ p ∉ cells i,
      X (bitFlip (e i) x) p.1 p.2 = X x p.1 p.2 := by
    rintro ⟨a,b⟩ h
    change X _ a b = X x a b
    by_cases ha : ∃ l : Fin r, a = Fin.castLE hrn l
    case neg =>
      push_neg at ha
      simp [X,Matrix.mul_apply,coord,ha]
    by_cases hb : ∃ l : Fin r, b = Fin.castLE hrm l
    case neg =>
      push_neg at hb
      simp [X,Matrix.mul_apply,coord,hb]
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    have diff : orderPair u v ≠ e i := fun eq =>
      h (mem_filter.mpr ⟨mem_univ _,u,v,rfl,eq⟩)
    simp [X,coord_right,coord_left,M,core,bitFlip,diff]
  have dis (i j) (h : i ≠ j) : Disjoint (cells i) (cells j) := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨a,b,rfl,eq⟩ := (mem_filter.mp hp).2
    obtain ⟨a',b',eq',eq''⟩ := (mem_filter.mp hp').2
    simp only [Prod.mk.injEq,Fin.castLE_inj] at eq'
    obtain ⟨rfl,rfl⟩ := eq'
    exact h (e.injective (eq.symm.trans eq''))
  refine ⟨⟨_,cells,_,inferInstance,inferInstance,X,fun i => bitFlip (e i),ne,same,dis⟩,
    count_upper r,z,?_⟩
  intro x
  obtain ⟨Q,v,g,g',pos,eq⟩ := spec x
  let S : CompactSVD (X x) r :=
    ⟨coord hrn * Q,coord hrm * Q,v,pad_gram hrn Q g,pad_gram hrm Q g,pos,by
      simp only [X,M,eq,Matrix.transpose_mul,Matrix.mul_assoc]⟩
  exact ⟨S,Prod.ext (funext (pad_score hrn Q g')) (funext (pad_score hrm Q g'))⟩
open private mean_power from MatrixCompletion.LevMean in
open private miss_exp from MatrixCompletion.HigherEntrySigns in
theorem higher_iid_core_signs (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (dense : n ≤ 2*r) (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    1-δ ≤ Real.exp (-((r:ℝ)*n)/8*Real.exp (-(8*(k:ℝ)/((r:ℝ)*n)))) := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  obtain ⟨j,eq,P,A,good⟩ := ok
  have jk : k = j := Nat.cast_injective eq
  subst j
  obtain ⟨F,count,z,hz⟩ := higher_core_bits hrm hmn
  have big : 2 ≤ F.k := by
    have := (Nat.mul_le_mul hr hr).trans count
    omega
  have kp : 0 < F.k := by omega
  have many : (r:ℝ)*n ≤ 4*F.k := by
    have : r*n ≤ 4*F.k := by
      refine (Nat.mul_le_mul_left _ dense).trans ?_
      rw [mul_left_comm]
      omega
    exact_mod_cast this
  have low := miss_exp (k:=k) (x:=1/(F.k:ℝ)) (y:=8*k/((r:ℝ)*n)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by
      linarith only [show (2:ℝ) ≤ F.k by exact_mod_cast big])) (by
        field_simp
        linarith only [mul_le_mul_of_nonneg_left many (Nat.cast_nonneg (α:=ℝ) k)])
  let p := P z
  let u (i : Fin F.k) := ∑ e ∈ F.cells i, p.prob e
  have upper (i) : u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have mass : ∑ i, u i ≤ 1 := by
    have ds : (↑(univ : Finset (Fin F.k)) : Set _).PairwiseDisjoint F.cells :=
      fun i _ j _ ne => F.disj i j ne
    rw [show (∑ i, u i) = ∑ e ∈ univ.biUnion F.cells, p.prob e from (sum_biUnion ds).symm]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have kpos : (0:ℝ) < F.k := by positivity
  have first := low.trans (pow_le_pow_left₀
    (sub_nonneg.mpr ((div_le_one kpos).mpr (by exact_mod_cast kp : (1:ℝ) ≤ F.k)))
    (sub_le_sub_left (div_le_div_of_nonneg_right mass kpos.le) _) k)
  have m := (mul_le_mul (show (r:ℝ)*n/4 ≤ F.k by linarith only [many]) first
    (Real.exp_pos _).le (Nat.cast_nonneg _)).trans
    (mean_power kpos u upper)
  refine (iid_paired_bound P A rp good F z hz).trans (Real.exp_le_exp.mpr ?_)
  change -(∑ i, (1-u i)^k)/2 ≤ _
  linarith only [m]

open private entry_loss_le from MatrixCompletion.HigherEntryBudget in
theorem higher_iid_core_budget (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1)
    (dense : n ≤ 2*r) :
    higherEntryRate n r δ / 2^30 ≤ iidMinimax n m r δ := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have target : (iidBudgets n m r δ).Nonempty := by
    let e := min δ (1/10)
    let k := ⌈2^44*dimRate n m r e⌉₊
    refine ⟨k,k,rfl,productPlan np mp r,nuclearDecoder n m k,fun X S => ?_⟩
    exact (iid_upper np mp rp hmn (lt_min hd (by norm_num)) (min_le_right _ _)
      (Nat.le_ceil _) S).trans (min_le_left _ _)
  apply le_csInf target
  rintro _ ⟨k,rfl,ok⟩
  have succ : (k:ℝ) ∈ iidBudgets n m r δ := ⟨k,rfl,ok⟩
  have fl := entry_iid_floor floor hrm hu succ
  have low := higher_iid_core_signs hr hrm hmn dense succ
  have lg := higher_log_estimate (n:=r*n) (x:=8*k/((r:ℝ)*n)) (by positivity)
    (higher_loss_pos hd hu) (by positivity) (by
      rw [Nat.cast_mul]
      exact (entry_loss_le hd hu).trans low)
  rw [Nat.cast_mul] at lg
  have bound := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ (r:ℝ)*n)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (r:ℝ)*n ≠ 0)] at bound
  unfold higherEntryRate
  linarith only [bound,fl,Nat.cast_nonneg (α:=ℝ) k]

end
end MatrixCompletion.Nonadaptive
