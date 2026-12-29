import MatrixCompletion.NAEnvelope
import MatrixCompletion.NARows

/-! # Independent row signs with a prescribed rank-one column support

The left singular vector is flat up to signs. The right singular vector is
the normalized indicator of the specified set of columns.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

open private flipRow from MatrixCompletion.NARows in
/-- A rank-one family with one independent sign per row and zero columns
outside the specified set. -/
theorem imp_family {n m : ℕ} {α : ℝ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (T : Finset (Fin m)) (ht : T.card = ⌈(m:ℝ)/α⌉₊) :
    ∃ F : HiddenFamily n m 1 α,
      (∃ e : Fin F.k ≃ Fin n, ∀ i, F.cells i = ({e i} : Finset (Fin n)) ×ˢ T) ∧
      ∀ b i j, j ∉ T → F.matrix b i j = 0 := by
  have ap := zero_lt_one.trans_le ha
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have low : (m:ℝ)/α ≤ T.card := by rw [ht]; exact Nat.le_ceil _
  have tp : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) low
  let U (b : Fin n → Bool) : Mat n 1 :=
    fun i _ => if b i then -√(1/(n:ℝ)) else √(1/(n:ℝ))
  let V : Mat m 1 := fun j _ => if j ∈ T then √(1/(T.card:ℝ)) else 0
  let X (b : Fin n → Bool) := U b * V.transpose
  have usq (b i k) : (U b i k)^2 = 1/(n:ℝ) := by
    dsimp [U]
    split <;> simp
  have vsq (j k) : (V j k)^2 = if j ∈ T then 1/(T.card:ℝ) else 0 := by
    dsimp [V]
    split <;> simp
  have gramU (b) : (U b).transpose * U b = 1 := by
    ext i j
    have one : i = j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, usq,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
    field_simp
  have gramV : V.transpose * V = 1 := by
    ext i j
    have one : i = j := Subsingleton.elim _ _
    subst j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, vsq,
      Matrix.one_apply_eq, ← sum_filter]
    simp [nsmul_eq_mul, tp.ne']
  have vanish (b i j) (hj : j ∉ T) : X b i j = 0 := by
    simp [X, Matrix.mul_apply, V, hj]
  have inj (i : Fin n) (b) : X b ≠ X (flipRow i b) := by
    intro heq
    have recover (c) : X c * V = U c := by
      unfold X
      rw [Matrix.mul_assoc, gramV, Matrix.mul_one]
    have eq := congrArg (fun M => M * V) heq
    change X b * V = X (flipRow i b) * V at eq
    rw [recover, recover] at eq
    have e := congrFun (congrFun eq i) 0
    have pos : 0 < (√(n:ℝ))⁻¹ := by positivity
    cases hb : b i <;> simp [U,flipRow,hb] at e <;> linarith only [e, pos]
  refine ⟨⟨⟨n,fun i => ({i} : Finset (Fin n)) ×ˢ T, Fin n → Bool,
    inferInstance, inferInstance, X, flipRow, inj, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨Equiv.refl _, fun _ => rfl⟩, vanish⟩
  · rintro i b ⟨j,l⟩ h
    by_cases hl : l ∈ T
    · have ne : j ≠ i := fun e => h (mem_product.mpr ⟨mem_singleton.mpr e, hl⟩)
      simp [X, Matrix.mul_apply, U, flipRow, ne]
    · exact (vanish _ _ _ hl).trans (vanish _ _ _ hl).symm
  · intro i j ne
    refine disjoint_left.mpr fun e he he' => ne ?_
    exact (mem_singleton.mp (mem_product.mp he).1).symm.trans
      (mem_singleton.mp (mem_product.mp he').1)
  · intro b
    let S : CompactSVD (X b) 1 :=
      ⟨U b, V, fun _ => 1, gramU b, gramV, fun _ => one_pos, by simp [X]⟩
    refine ⟨S, ?_, fun _ => rfl⟩
    simp only [Incoherent, S, Fin.sum_univ_one, usq, vsq, Nat.cast_one, mul_one]
    constructor
    · intro i
      exact div_le_div_of_nonneg_right ha (by positivity)
    · intro j
      split
      · apply (div_le_div_iff₀ tp mp).mpr
        rw [one_mul, mul_comm α]
        exact (div_le_iff₀ ap).mp low
      · positivity
  · intro i
    simp only [card_product, card_singleton, one_mul, min_eq_right hmn, Nat.cast_one, mul_one]
    have pos : 0 < min α (m:ℝ) := by positivity
    have one : 1 ≤ (m:ℝ) / min α (m:ℝ) :=
      (one_le_div pos).mpr (min_le_right _ _)
    have cmp : (m:ℝ) / α ≤ (m:ℝ) / min α (m:ℝ) :=
      div_le_div_of_nonneg_left mp.le pos (min_le_left _ _)
    rw [ht, mul_div_assoc]
    linarith only [one, cmp, Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/α)]
  · rw [max_eq_left hmn]
    change n ≤ 4 * n
    omega

end
end MatrixCompletion.Nonadaptive
