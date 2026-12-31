import MatrixCompletion.HigherImpDet
import MatrixCompletion.ImpDet

/-! # Deterministic masks at rank one with strictly imperfect scores -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

open private pivot_indices from MatrixCompletion.ImpDet in
private theorem det_pivot {n m : ℕ} {α δ : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 ≤ δ) :
    EnvelopeFeasible .deterministic n m 1 α δ (4*(n:ℝ)*(1 + m*(1-1/α))) := by
  refine ⟨0,?_⟩
  intro u v su sv _
  simp only [Nat.cast_one,mul_one] at su sv
  obtain ⟨I,ic,rows⟩ := pivot_indices (hm.trans_le hmn) ha u su
  obtain ⟨J,jc,cols⟩ := pivot_indices hm ha v sv
  let Ω : Sample n m := (I ×ˢ univ) ∪ (univ ×ˢ J)
  have law := point_law Ω
  refine ⟨point Ω,law,⟨Ω,rfl⟩,?_,?_⟩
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

/-- The two experiments have comparable deterministic budgets at rank one,
including for arbitrarily small positive slack and error zero. -/
theorem higher_imp_det_one {n m : ℕ} {μ δ : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 < μ) (hd : 0 ≤ δ) (hu : δ < 1) :
    (↑(n * (m - ⌈(m:ℝ)/μ⌉₊ + 1)) : ℝ) ≤ blindBudget .deterministic n m 1 μ δ ∧
    blindBudget .deterministic n m 1 μ δ ≤ envelopeBudget .deterministic n m 1 μ δ ∧
    envelopeBudget .deterministic n m 1 μ δ ≤ 8 * (↑(n * (m - ⌈(m:ℝ)/μ⌉₊ + 1)) : ℝ) := by
  have link {x : ℝ} (f : EnvelopeFeasible .deterministic n m 1 μ δ x) :
      BlindFeasible .deterministic n m 1 μ δ x := f.hidden one_pos hm hmn ha.le
  have lo : ∀ x ∈ {x | BlindFeasible .deterministic n m 1 μ δ x},
      (↑(n * (m - ⌈(m:ℝ)/μ⌉₊ + 1)) : ℝ) ≤ x := by
    intro x h
    simpa only [Nat.cast_one, mul_one] using higher_imp_det_lower one_pos hm hmn ha hu h
  have lb : BddBelow {x | BlindFeasible .deterministic n m 1 μ δ x} :=
    ⟨_,fun x h => lo x h⟩
  have lb' : BddBelow {x | EnvelopeFeasible .deterministic n m 1 μ δ x} :=
    ⟨_,fun x h => lo x (link h)⟩
  have ok := det_pivot hm hmn ha.le hd
  refine ⟨le_csInf ⟨_,link ok⟩ lo, le_csInf ⟨_,ok⟩ (fun _ h => csInf_le lb (link h)),
    (csInf_le lb' ok).trans ?_⟩
  have ap := zero_lt_one.trans ha
  have cap : ⌈(m:ℝ)/μ⌉₊ ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) ha.le)
  have upper : 1 + m*(1-1/μ) ≤ 2*(↑(m - ⌈(m:ℝ)/μ⌉₊ + 1):ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub cap, Nat.cast_one, mul_sub, mul_one, ← mul_div_assoc, mul_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/μ),
      (show (⌈(m:ℝ)/μ⌉₊:ℝ) ≤ m by exact_mod_cast cap)]
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg n)]

end MatrixCompletion.Nonadaptive
