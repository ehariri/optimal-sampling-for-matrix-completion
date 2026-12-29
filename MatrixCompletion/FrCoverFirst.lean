import MatrixCompletion.FrCoverBorel
import MatrixCompletion.FrCoverEndpoint
import MatrixCompletion.FrEntryUpTransfer

/-! # The first positive Borel count with strict slack

Each matrix has an identifying cross of exactly r(n+m-r) entries.
Even a single prescribed ordering of that cross has positive probability
under uniform iid sampling. The same count works for successive and
fixed-size masks. The short-record obstruction proves optimality.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k : ℕ} {α s b : ℝ}

open private basis_rows from MatrixCompletion.BorUniqueCross in
theorem fr_bor_cross (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (α : ℝ) :
    FrIID n m r (r*(n+m-r)) α ((1/(↑(n*m):ℝ))^(r*(n+m-r))) := by
  intro _ _ _ _ _
  let D := r*(n+m-r)
  let p := uniformLaw (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm)
  obtain ⟨A,good⟩ := bor_unique n m r
  refine ⟨p,fun x => A (univ.image x),?_⟩
  intro X S _ _
  obtain ⟨x,hx⟩ := basis_rows S.U S.orthU
  obtain ⟨y,hy⟩ := basis_rows S.V S.orthV
  let Ω := crossMask x y
  have uniq : SameRankUnique r Ω X :=
    cross_recovery S x y hx hy
      (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
      (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
  let e : Fin D ≃ Ω := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe]; exact cross_embedding_card x y)).symm
  let z (i : Fin D) := (e i).val
  have range : univ.image z = Ω := by
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨a,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg
    (prod_nonneg fun _ _ => p.nonneg _) ((A (univ.image i)).nonneg (univ.image i) X))
    (mem_univ z))
  rw [range,good Ω X S uniq,mul_one]
  simp [p,uniformLaw]

theorem FrBor.fixed_of_successive (h : FrBor .successive n m r α s b) :
    FrBor .fixed n m r α s b := by
  obtain ⟨k,plan⟩ := h
  refine ⟨k,fun u v su sv real => ?_⟩
  obtain ⟨w,hw,adm,c,ok⟩ := plan u v su sv real
  exact ⟨w,hw,Successive.fixed (k:=k) adm,c,ok⟩

/-- The same first positive count holds in all three fixed-count models. -/
theorem fr_bor_first (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α) :
    let D := r*(n+m-r)
    IsLeast {k : ℕ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ FrIID n m r k α s} D ∧
    IsLeast {b : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ FrBor .successive n m r α s b} (D:ℝ) ∧
    IsLeast {b : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ FrBor .fixed n m r α s b} (D:ℝ) := by
  intro D
  have rp : 0 < r := by omega
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  let q := (1/(↑(n*m):ℝ))^D
  have hp : 0 < q := by unfold q; positivity
  have top : q ≤ 1 := pow_le_one₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.mul_pos hn hm) |>.trans_eq
      (by norm_num : (1:ℝ)/1 = 1))
  have iid : FrIID n m r D α q := fr_bor_cross rp hrm hmn α
  have succ : FrBor .successive n m r α q D := (iid.successive hn hm).increase (min_le_left _ _)
  refine ⟨⟨⟨q,hp,top,iid⟩,?_⟩,⟨⟨q,hp,top,succ⟩,?_⟩,⟨⟨q,hp,top,succ.fixed_of_successive⟩,?_⟩⟩
  · rintro _ ⟨s,hs,_,ok⟩
    exact fr_bor_iid_floor hr hrm hmn ha hs ok
  · rintro _ ⟨s,hs,_,ok⟩
    exact fr_bor_succ_floor hr hrm hmn ha hs ok
  · rintro _ ⟨s,hs,_,ok⟩
    exact fr_bor_fixed_floor hr hrm hmn ha hs ok


private theorem point_ok (d : Model) (hn : 0 < n) (hm : 0 < m)
    (r : ℕ) (α : ℝ) (T : Sample n m) (h : ∀ X : Mat n m, s ≤ (copyRule n m).success T X) :
    FrBor d n m r α s T.card := by
  refine ⟨T.card,fun _ _ _ _ _ => ⟨point T,point_law T,point_allowed d hn hm T,(point_cost _).le,
    Sample n m,inferInstance,id,point T,(point_law T).1,(point_law T).2,
    fun _ => rfl,fun _ => copyRule n m,?_⟩⟩
  intro X _ _ _
  simpa [point,ite_mul] using h X

theorem fr_bor_full (d : Model) (hn : 0 < n) (hm : 0 < m) (r : ℕ) (α : ℝ) :
    FrBor d n m r α 1 (↑(n*m)) := by
  simpa only [card_univ,Entry,Fintype.card_prod,Fintype.card_fin] using
    point_ok d hn hm r α univ (s:=1) (fun X => (copy_success X).ge)

theorem fr_bor_empty (d : Model) (hn : 0 < n) (hm : 0 < m) (r : ℕ) (α : ℝ) :
    FrBor d n m r α 0 0 := by
  simpa only [card_empty,Nat.cast_zero] using point_ok d hn hm r α ∅
    (s:=0) (fun X => (copyRule n m).nonneg ∅ X)

theorem fr_bor_iid_empty (hn : 0 < n) (hm : 0 < m) (r : ℕ) (α : ℝ) :
    FrIID n m r 0 α 0 := by
  intro _ _ _ _ _
  let p := uniformLaw hn hm
  refine ⟨p,fun _ => copyRule n m, fun X _ _ _ => sum_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun _ _ => p.nonneg _) ((copyRule n m).nonneg _ X)⟩

theorem fr_bor_iid_no_certainty (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α) :
    ¬ FrIID n m r k α 1 := by
  intro iid
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  apply fr_iid_zero (b := (k:ℝ)) hr hrm hmn ha
  simpa only [sub_self] using (iid.feasible hn hm).hidden hn hm

/-- The lower bound for a pointwise decoder applies to every Borel design. -/
theorem fr_bor_certainty_lower (d : Model) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hmn : m ≤ n) (ha : 1 < α) (ok : FrBor d n m r α 1 b) :
    (↑(n*m):ℝ)/2 < b := by
  have feasible : BlindFeasible d n m r α 0 b := by
    simpa only [sub_self] using ok.feasible.hidden (by omega) hrm hmn ha.le
  have lb : BddBelow {x | BlindFeasible d n m r α 0 x} := by
    refine ⟨0,fun x h => ?_⟩
    obtain ⟨_,w,hw,_,bound,_⟩ := h
    exact le_trans (sum_nonneg (fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _))) bound
  obtain ⟨half,low,_⟩ := fr_mask_zero d hr hrm hmn ha
  exact half.trans_le (low.trans (csInf_le lb feasible))

theorem fr_bor_zero_cost (d : Model) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hmn : m ≤ n) (ha : 1 < α) :
    IsLeast {b | FrBor d n m r α 0 b} 0 := by
  refine ⟨fr_bor_empty d (by omega) (by omega) r α,?_⟩
  intro b ok
  obtain ⟨_,w,hw,_,bound,_⟩ := fr_bor_floor hr hrm hmn ha ok
  exact le_trans (sum_nonneg (fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _))) bound

end
end MatrixCompletion.Nonadaptive

