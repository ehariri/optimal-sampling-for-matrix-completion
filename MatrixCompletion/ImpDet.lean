import MatrixCompletion.NAEnvelope

/-! # A deterministic mask from rank-one leverage upper bounds

On either axis omit a set whose envelope mass is strictly less than one.
The retained indices then contain a positive leverage for every target
compatible with the envelope. Observing their full rows and columns
therefore includes a nonzero pivot and its cross.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

private theorem light_subset {d k : ℕ} {a : ℝ} (u : Fin d → ℝ)
    (S : Finset (Fin d)) (hk : k ≤ S.card) (mass : ∑ i ∈ S, u i ≤ S.card * a) :
    ∃ T ⊆ S, T.card = k ∧ ∑ i ∈ T, u i ≤ k * a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le hk with eq | lt
    · exact ⟨S,Subset.rfl,eq.symm,by rwa [eq]⟩
    have pos : 0 < S.card := by omega
    obtain ⟨x,hx,large⟩ := exists_max_image S u (card_pos.mp pos)
    have next : ∑ i ∈ S.erase x, u i ≤ (S.erase x).card * a := by
      rcases le_total a (u x) with high | low
      · rw [card_erase_of_mem hx, Nat.cast_sub pos, Nat.cast_one]
        linarith only [high,mass,sum_erase_add S u hx]
      · rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun i hi => (large i (mem_of_mem_erase hi)).trans low
    obtain ⟨T,sub,card,small⟩ := ih (S.erase x) (erase_ssubset hx)
      (by rw [card_erase_of_mem hx]; omega) next
    exact ⟨T,sub.trans (erase_subset _ _),card,small⟩

/-- Remove just under d/α indices of low total weight. The strict cutoff
also works when d/α is an integer. -/
private theorem pivot_indices {d : ℕ} {α : ℝ} (hd : 0 < d) (ha : 1 ≤ α)
    (u : Fin d → ℝ) (mass : ∑ i, u i ≤ α) :
    ∃ I : Finset (Fin d), (I.card : ℝ) ≤ 1 + d*(1-1/α) ∧
      ∀ U : Mat d 1, U.transpose * U = 1 → (∀ i, lev U i ≤ u i) →
        ∃ i ∈ I, 0 < lev U i := by
  have ap : 0 < α := zero_lt_one.trans_le ha
  let k := ⌈(d:ℝ)/α⌉₊-1
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have pos := div_pos dp ap
  have val : (k:ℝ) = (⌈(d:ℝ)/α⌉₊:ℝ)-1 := by
    unfold k
    rw [Nat.cast_sub (Nat.ceil_pos.mpr pos),Nat.cast_one]
  have lt : (k:ℝ) < d/α := by linarith only [val,Nat.ceil_lt_add_one pos.le]
  have kd : k ≤ d := by exact_mod_cast lt.le.trans (div_le_self dp.le ha)
  obtain ⟨T,_,card,small⟩ := light_subset (k:=k) (a:=α / d) u univ
    (by simpa using kd) (by rw [card_univ,Fintype.card_fin,mul_div_cancel₀ _ dp.ne']; exact mass)
  refine ⟨Tᶜ,?_,?_⟩
  · rw [card_compl,Fintype.card_fin,card,Nat.cast_sub kd,mul_sub,mul_one,
      ← mul_div_assoc,mul_one]
    linarith only [val,Nat.le_ceil ((d:ℝ)/α)]
  · intro U gram dom
    have bound : ∑ i ∈ T, u i < 1 := by
      refine small.trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ dp, one_mul]
      exact (lt_div_iff₀ ap).mp lt
    by_contra! bad
    have outside : ∑ i ∈ Tᶜ, lev U i ≤ 0 := sum_nonpos bad
    have inside := (sum_le_sum (s:=T) fun i _ => dom i).trans_lt bound
    have all := sum_add_sum_compl T (lev U)
    rw [sum_lev U gram,Nat.cast_one] at all
    linarith only [outside,inside,all]

/-- A deterministic joint plan for every pair of envelope vectors, with
zero error, requiring no divisibility or strictly positive score assumptions. -/
theorem imp_det {n m : ℕ} {α δ : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 ≤ δ) :
    EnvelopeFeasible .joint n m 1 α δ (4*(n:ℝ)*(1 + m*(1-1/α))) := by
  refine ⟨0,?_⟩
  intro u v su sv _
  simp only [Nat.cast_one,mul_one] at su sv
  obtain ⟨I,ic,rows⟩ := pivot_indices (hm.trans_le hmn) ha u su
  obtain ⟨J,jc,cols⟩ := pivot_indices hm ha v sv
  let Ω : Sample n m := (I ×ˢ univ) ∪ (univ ×ˢ J)
  have law := point_law Ω
  refine ⟨point Ω,law,trivial,?_,?_⟩
  · rw [point_cost]
    have size : Ω.card ≤ I.card*m+n*J.card := by
      simpa only [card_product,card_univ,Fintype.card_fin] using
        card_union_le (I ×ˢ (univ : Finset (Fin m))) ((univ : Finset (Fin n)) ×ˢ J)
    have nm : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have slack : 0 ≤ 1-1/α := sub_nonneg.mpr (div_le_self zero_le_one ha)
    have crude := (Nat.cast_le (α:=ℝ)).mpr size
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at crude
    nlinarith only [crude,nm,Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_right ic (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left jc (Nat.cast_nonneg n),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg m)) slack]
  · refine ⟨Sample n m,inferInstance,id,point Ω,law.1,law.2,fun _ => rfl,
      rankDecoder n m 1,?_⟩
    intro X S hu hv
    obtain ⟨i,hi,pi⟩ := rows S.U S.orthU hu
    obtain ⟨j,hj,pj⟩ := cols S.V S.orthV hv
    have ok : SameRankUnique 1 Ω X := pivot_recovery S i j pi pj
      (fun b => mem_union_left _ (mem_product.mpr ⟨hi,mem_univ b⟩))
      (fun a => mem_union_right _ (mem_product.mpr ⟨mem_univ a,hj⟩))
    refine (rankDecoder_risk law S).trans ?_
    rw [chance_point,if_pos ok,sub_self]
    exact hd

end MatrixCompletion.Nonadaptive
