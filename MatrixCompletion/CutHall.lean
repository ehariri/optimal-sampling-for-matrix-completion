import Mathlib

/-! # Fractional Hall inequalities for finite sets

Replicate each target and observation an integral number of times.
An ordinary matching between copies gives an allocation for rounded
capacities. A convergent subsequence removes the rounding error.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Filter Topology

variable {I J : Type} [Fintype I] [Fintype J]

/-- Integer demands and capacities are matched by assigning each copy
of a target to a distinct copy of one of its neighbors. -/
private theorem integral_hall (N : I → Finset J) (c : J → ℕ) (d : ℕ)
    (cut : ∀ S : Finset I, d * S.card ≤ ∑ j ∈ S.biUnion N, c j) :
    ∃ a : I → J → ℝ, (∀ i j, 0 ≤ a i j) ∧
      (∀ i, (d:ℝ) = ∑ j ∈ N i, a i j) ∧ (∀ j, ∑ i, a i j ≤ (c j:ℝ)) := by
  let copies (j : J) := (univ : Finset (Fin (c j)))
  let T (x : I × Fin d) := (N x.1).sigma copies
  have hall (U : Finset (I × Fin d)) : U.card ≤ (U.biUnion T).card := by
    let S := U.image Prod.fst
    have sub : U ⊆ S ×ˢ univ := fun x hx =>
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have cover : (S.biUnion N).sigma copies ⊆ U.biUnion T := by
      intro y hy
      obtain ⟨mem,copy⟩ := mem_sigma.mp hy
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨x,hx,mem_sigma.mpr ⟨hj,copy⟩⟩
    calc
      U.card ≤ (S ×ˢ (univ : Finset (Fin d))).card := card_le_card sub
      _ = d*S.card := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ S.biUnion N, c j := cut S
      _ = ((S.biUnion N).sigma copies).card := by simp [card_sigma,copies]
      _ ≤ (U.biUnion T).card := card_le_card cover
  obtain ⟨f,hf,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  let a (i : I) (j : J) := ∑ x : Fin d, if (f (i,x)).1 = j then (1:ℝ) else 0
  refine ⟨a,fun _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl,?_,?_⟩
  · intro i
    have near (x : Fin d) : (f (i,x)).1 ∈ N i := (mem_sigma.mp (mem (i,x))).1
    unfold a
    rw [sum_comm]
    simp [sum_ite_eq,near]
  · intro j
    let g (y : Σ j, Fin (c j)) : ℝ := if y.1 = j then 1 else 0
    calc
      ∑ i, a i j = ∑ x : I × Fin d, g (f x) := by rw [Fintype.sum_prod_type]
      _ = ∑ y ∈ univ.image f, g y := by rw [sum_image hf.injOn]
      _ ≤ ∑ y, g y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => ite_nonneg zero_le_one le_rfl)
      _ = c j := by
        rw [Fintype.sum_sigma,sum_eq_single j]
        · simp [g]
        · intro i _ ne
          simp [g,ne]
        · simp

/-- Rounding demands down and capacities up preserves all cuts. -/
private theorem rounded_hall (N : I → Finset J) (w : J → ℝ) (q : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 ≤ q)
    (cut : ∀ S : Finset I, q * S.card ≤ ∑ j ∈ S.biUnion N, w j)
    (L : ℝ) (hL : 0 < L) :
    ∃ a : I → J → ℝ, (∀ i j, 0 ≤ a i j) ∧
      (∀ i, q - 1/L ≤ ∑ j ∈ N i, a i j) ∧ (∀ j, ∑ i, a i j ≤ w j + 1/L) := by
  let d := ⌊q*L⌋₊
  let c (j : J) := ⌈w j*L⌉₊
  have bound (S : Finset I) : d * S.card ≤ ∑ j ∈ S.biUnion N, c j := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_sum]
    calc
      (d:ℝ)*S.card ≤ q*L*S.card :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hq hL.le)) (Nat.cast_nonneg _)
      _ = q*S.card*L := by ring
      _ ≤ (∑ j ∈ S.biUnion N, w j) * L := mul_le_mul_of_nonneg_right (cut S) hL.le
      _ ≤ ∑ j ∈ S.biUnion N, (c j:ℝ) := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => Nat.le_ceil _
  obtain ⟨a,nn,row,col⟩ := integral_hall N c d bound
  refine ⟨fun i j => a i j / L,fun i j => div_nonneg (nn i j) hL.le,?_,?_⟩
  · intro i
    rw [← sum_div,← row,le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (q*L)).le)
  · intro j
    rw [← sum_div,div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
    exact (col j).trans (Nat.ceil_lt_add_one (mul_nonneg (hw j) hL.le)).le

/-- Finite fractional Hall theorem. Every target can receive mass q from
its neighbors exactly when all target subsets have sufficient capacity.
Here we establish the sufficiency direction. -/
theorem cut_hall (N : I → Finset J) (w : J → ℝ) (q : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 ≤ q)
    (cut : ∀ S : Finset I, q * S.card ≤ ∑ j ∈ S.biUnion N, w j) :
    ∃ a : I → J → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, q ≤ ∑ j ∈ N i, a i j) ∧
      (∀ j, ∑ i, a i j ≤ w j) := by
  choose A nn row col using fun k : ℕ =>
    rounded_hall N w q hw hq cut ((k:ℝ)+1) (by positivity)
  let upper : I → J → ℝ := fun _ j => w j + 1
  have inside (k : ℕ) : A k ∈ Set.Icc (0 : I → J → ℝ) upper := by
    refine ⟨nn k,fun i j => ?_⟩
    have h := single_le_sum (f := fun i => A k i j) (fun i _ => nn k i j) (mem_univ i)
    have small : 1 / ((k:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
    exact h.trans ((col k j).trans (add_le_add le_rfl small))
  obtain ⟨a,ha,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq inside
  have coord (i : I) (j : J) : Tendsto (fun k => A (φ k) i j) atTop (𝓝 (a i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j
  have err : Tendsto (fun k => 1 / ((φ k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  refine ⟨a,ha.1,?_,?_⟩
  · intro i
    have lo : Tendsto (fun k => q - 1 / ((φ k:ℝ)+1)) atTop (𝓝 q) := by
      simpa only [sub_zero] using tendsto_const_nhds (x:=q) |>.sub err
    have sum : Tendsto (fun k => ∑ j ∈ N i, A (φ k) i j) atTop (𝓝 (∑ j ∈ N i, a i j)) :=
      tendsto_finset_sum _ fun j _ => coord i j
    exact le_of_tendsto_of_tendsto lo sum (Eventually.of_forall fun k => row (φ k) i)
  · intro j
    have hi : Tendsto (fun k => w j + 1 / ((φ k:ℝ)+1)) atTop (𝓝 (w j)) := by
      simpa only [add_zero] using tendsto_const_nhds (x:=w j) |>.add err
    have sum : Tendsto (fun k => ∑ i, A (φ k) i j) atTop (𝓝 (∑ i, a i j)) :=
      tendsto_finset_sum _ fun i _ => coord i j
    exact le_of_tendsto_of_tendsto sum hi (Eventually.of_forall fun k => col (φ k) j)

end
end MatrixCompletion.Nonadaptive
