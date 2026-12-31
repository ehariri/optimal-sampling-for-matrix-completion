import MatrixCompletion.FrUnitPack

/-! # The field input and its Minkowski boxes

We isolate the required arithmetic existence statement. It asks only for
bounded root discriminants and a symmetry of the archimedean places.
No supply of units or packing condition enters that statement.
-/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open Module NumberField NumberField.InfinitePlace Finset Classical
open scoped NNReal ENNReal nonZeroDivisors
variable {f M : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ}

/-- The signature and symmetry of one field in the construction.
The involution fixes the first block of places and exchanges the last two. -/
structure FieldData (L : Type) [Field L] [NumberField L] (f : ℕ) (B : ℝ) where
  disc : |(discr L : ℝ)| ≤ B ^ finrank ℚ L
  complex : ∀ w : InfinitePlace L, w.mult = 2
  index : (Fin f ⊕ Fin f ⊕ Fin f) ≃ InfinitePlace L
  tau : 𝓞 L ≃+* 𝓞 L
  fix : ∀ i a, index (.inl i) (tau a : L) = index (.inl i) (a : L)
  forward : ∀ i a, index (.inr (.inl i)) (tau a : L) = index (.inr (.inr i)) (a : L)
  backward : ∀ i a, index (.inr (.inr i)) (tau a : L) = index (.inr (.inl i)) (a : L)

/-- Unbounded degrees in the specified bounded-root-discriminant family. -/
def Tower : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ f : ℕ, N ≤ f ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (FieldData L f B)

namespace FieldData

variable (D : FieldData L f B)

abbrev fixed (i : Fin f) := D.index (.inl i)
abbrev plus (i : Fin f) := D.index (.inr (.inl i))
abbrev minus (i : Fin f) := D.index (.inr (.inr i))

include D in
theorem card : Fintype.card (InfinitePlace L) = 3*f := by
  rw [← Fintype.card_congr D.index]
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

include D in
theorem degree : finrank ℚ L = 6*f := by
  rw [← InfinitePlace.sum_mult_eq]
  simp only [D.complex,sum_const,card_univ,D.card,smul_eq_mul]
  omega

/-- Prescribed opposite logarithms on the paired places. -/
def target (t : Fin f → Fin M) (w : InfinitePlace L) : ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => 4*(t i).val) (fun i => -(4*(t i).val)))
    (D.index.symm w)

@[simp] theorem target_fixed (t : Fin f → Fin M) (i : Fin f) : D.target t (D.fixed i) = 0 := by
  simp [target,fixed]
@[simp] theorem target_plus (t : Fin f → Fin M) (i : Fin f) :
    D.target t (D.plus i) = 4*(t i).val := by simp [target,plus]
@[simp] theorem target_minus (t : Fin f → Fin M) (i : Fin f) :
    D.target t (D.minus i) = -(4*(t i).val) := by simp [target,minus]

theorem target_sum (t : Fin f → Fin M) :
    ∑ w : InfinitePlace L, (w.mult : ℝ) * D.target t w = 0 := by
  rw [← Equiv.sum_comp D.index,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [D.complex,target,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
    mul_zero,sum_const_zero,zero_add,mul_neg,sum_neg_distrib,add_neg_cancel]

open NumberField.mixedEmbedding MeasureTheory in
private theorem minkowski_le (hB : 1 ≤ B) (d : |(discr L : ℝ)| ≤ B ^ finrank ℚ L) :
    (minkowskiBound L 1).toReal ≤ (2*B) ^ finrank ℚ L := by
  rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis,mixedEmbedding.finrank]
  simp only [Units.val_one,map_one,Rat.cast_one,ENNReal.ofReal_one,one_mul,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,ENNReal.coe_toReal,
    Real.coe_sqrt,coe_nnnorm,Int.norm_eq_abs]
  rw [mul_pow,mul_comm ((2:ℝ)^_)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have b := one_le_pow₀ (n:=finrank ℚ L) hB
  apply le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num)
    (by norm_num)))
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [b],d.trans (by nlinarith only [b])⟩

open NumberField.mixedEmbedding MeasureTheory in
theorem box (hB : 1 ≤ B) (t : Fin f → Fin M) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ ∀ w : InfinitePlace L, w (a : L) < 4*B * Real.exp (D.target t w) := by
  have hb := zero_lt_one.trans_le hB
  let g (w : InfinitePlace L) : ℝ≥0 := ⟨4*B * Real.exp (D.target t w),by positivity⟩
  suffices minkowskiBound L 1 < volume (convexBodyLT L g) from
    exists_ne_zero_mem_ringOfIntegers_lt L this
  rw [convexBodyLT_volume]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (by positivity)
    (show (1 : ℝ≥0∞) ≤ convexBodyLTFactor L by exact_mod_cast one_le_convexBodyLTFactor L))
  rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top L 1).ne ENNReal.coe_ne_top,
    ENNReal.coe_toReal,NNReal.coe_prod]
  have h : (∏ w : InfinitePlace L, ((g w ^ w.mult : ℝ≥0) : ℝ)) = (4*B)^finrank ℚ L := by
    simp only [g,NNReal.coe_pow,NNReal.coe_mk,mul_pow,← Real.exp_nat_mul]
    rw [prod_mul_distrib,← Real.exp_sum,D.target_sum,Real.exp_zero,mul_one,
      prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  rw [h]
  exact (minkowski_le hB D.disc).trans_lt
    (pow_lt_pow_left₀ (by linarith only [hb]) (by positivity) (Module.finrank_pos.ne'))

end FieldData
end
end MatrixCompletion.Nonadaptive.FrUnit
