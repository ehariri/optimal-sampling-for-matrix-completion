import MatrixCompletion.ImpRate

/-! # Fixed-size rank-one plans at high confidence and zero error -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage
variable {n m : ℕ} {α δ : ℝ}

open private pivot_indices from MatrixCompletion.ImpDet in
/-- Complete the forced cross to a common size before observing any entries.
The cost cap and therefore the padded size are independent of the profile. -/
private theorem forced_fixed (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) (hd : 0 ≤ δ) :
    EnvelopeFeasible .fixed n m 1 α δ (4*(n:ℝ)*(1 + m*(1-1/α))) := by
  let B := 4*(n:ℝ)*(1 + m*(1-1/α))
  let k := min (n*m) ⌊B⌋₊
  have slack : 0 ≤ 1-1/α := sub_nonneg.mpr (div_le_self zero_le_one ha)
  have budget : (k:ℝ) ≤ B :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by dsimp [B]; positivity))
  refine ⟨k,?_⟩
  intro u v su sv _
  simp only [Nat.cast_one,mul_one] at su sv
  obtain ⟨I,ic,rows⟩ := pivot_indices (hm.trans_le hmn) ha u su
  obtain ⟨J,jc,cols⟩ := pivot_indices hm ha v sv
  let Ω : Sample n m := (I ×ˢ univ) ∪ (univ ×ˢ J)
  have size : Ω.card ≤ k := by
    refine le_min (by simpa [Entry] using card_le_univ Ω) (Nat.le_floor ?_)
    have sz : Ω.card ≤ I.card*m+n*J.card := by
      simpa only [card_product,card_univ,Fintype.card_fin] using
        card_union_le (I ×ˢ (univ : Finset (Fin m))) ((univ : Finset (Fin n)) ×ˢ J)
    have nm : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have count := (Nat.cast_le (α:=ℝ)).mpr sz
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at count
    unfold B
    linarith only [count,nm,Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_right ic (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left jc (Nat.cast_nonneg n),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg m)) slack]
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ Ω) size
    (by simpa only [card_univ,Entry,Fintype.card_prod,Fintype.card_fin] using
      (show k ≤ n*m from min_le_left _ _))
  have law := point_law T
  have allowed := point_allowed .fixed (hm.trans_le hmn) hm T
  rw [card] at allowed
  refine ⟨point T,law,allowed,by rw [point_cost,card]; exact budget,
    Sample n m,inferInstance,id,point T,law.1,law.2,fun _ => rfl,rankDecoder n m 1,?_⟩
  intro X S hu hv
  obtain ⟨i,hi,pi⟩ := rows S.U S.orthU hu
  obtain ⟨j,hj,pj⟩ := cols S.V S.orthV hv
  have ok : SameRankUnique 1 T X := pivot_recovery S i j pi pj
    (fun b => sub (mem_union_left _ (mem_product.mpr ⟨hi,mem_univ b⟩)))
    (fun a => sub (mem_union_right _ (mem_product.mpr ⟨mem_univ a,hj⟩)))
  refine (rankDecoder_risk law S).trans ?_
  rw [chance_point,if_pos ok,sub_self]
  exact hd

open private draw_count from MatrixCompletion.ImpRate in
/-- At high confidence choose the cheaper of the padded deterministic cross
and a padded random cross with a geometric bound on failure. -/
theorem fix_high_upper (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ b, EnvelopeFeasible .fixed n m 1 α δ b ∧ b ≤ 4*n*impWidth m α δ := by
  have det := forced_fixed hm hmn ha hd.le
  rcases ha.eq_or_lt with ha|ha
  · refine ⟨_,det,?_⟩
    simp [impWidth,← ha]
  rw [impWidth,if_neg ha.ne']
  rcases le_total ((m:ℝ)*(1-1/α)) (Real.log (2/δ) / (-Real.log (1-1/α))) with he|he
  · rw [min_eq_left he]
    exact ⟨_,det,le_rfl⟩
  rw [min_eq_right he]
  obtain ⟨k,hk,tail,bd⟩ := draw_count ha hd hu
  refine ⟨_,imp_random_fixed hm hmn ha.le hk tail,?_⟩
  linarith only [mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α:=ℝ) n),
    show 0 ≤ (n:ℝ)*k by positivity]

/-- At zero error the forced cross gives the integer omission cap,
including when the ratio m/α is integral. -/
theorem fix_zero_upper (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    ∃ b, EnvelopeFeasible .fixed n m 1 α 0 b ∧
      b ≤ 8*n*((m:ℝ) - (⌈(m:ℝ)/α⌉₊:ℝ) + 1) := by
  refine ⟨_,forced_fixed hm hmn ha le_rfl,?_⟩
  have ap : 0 < α := zero_lt_one.trans_le ha
  have hl : ⌈(m:ℝ)/α⌉₊ ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  have one : 1 ≤ (m:ℝ) - (⌈(m:ℝ)/α⌉₊:ℝ) + 1 := by
    linarith only [show (⌈(m:ℝ)/α⌉₊:ℝ) ≤ m by exact_mod_cast hl]
  have slack : m*(1-1/α) ≤ (m:ℝ) - (⌈(m:ℝ)/α⌉₊:ℝ) + 1 := by
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ m/α)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add one slack) (Nat.cast_nonneg (α:=ℝ) n)]

end MatrixCompletion.Nonadaptive
