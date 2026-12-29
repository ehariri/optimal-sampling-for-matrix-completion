import MatrixCompletion.FrUnitTower

/-! # Bounding discriminants under adjoining a fixed integral radical -/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open Module NumberField Finset Classical

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]

private def em (e : ι ≃ (L →+* ℂ)) (v : ι → L) : Matrix ι ι ℂ :=
  Matrix.of fun i j => e j (v i)

private theorem det_discr (e : ι ≃ (L →+* ℂ))
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 L) ≃ ι) :
    ‖(em e (integralBasis L ∘ s.symm)).det‖ ^ 2 = |(discr L : ℝ)| := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (integralBasis L ∘ s.symm) (e.trans RingHom.equivRatAlgHom)
  rw [Algebra.discr_reindex, ← coe_discr, map_intCast] at h
  rw [← norm_pow, ← Complex.norm_intCast]
  exact congrArg norm h.symm

private theorem disc_le (e : ι ≃ (L →+* ℂ)) (v : ι → L) (hv : ∀ i, IsIntegral ℤ (v i))
    (h : (em e v).det ≠ 0) : |(discr L : ℝ)| ≤ ‖(em e v).det‖ ^ 2 := by
  let s : Module.Free.ChooseBasisIndex ℤ (𝓞 L) ≃ ι := Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_basis (integralBasis L), Fintype.card_congr e, Embeddings.card])
  let b := (RingOfIntegers.basis L).reindex s
  let w (i : ι) : 𝓞 L := ⟨v i, hv i⟩
  let P := b.toMatrix w
  have he : em e v = ((Int.castRingHom ℂ).mapMatrix P).transpose *
      em e (integralBasis L ∘ s.symm) := by
    ext i j
    let r := (e j).comp (algebraMap (𝓞 L) L)
    change r (w i) = _
    have hw : w i = ∑ k, b k * algebraMap ℤ (𝓞 L) (P k i) :=
      (congrFun (b.toMatrix_map_vecMul w) i).symm
    rw [hw, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm, algebraMap_int_eq, Int.coe_castRingHom, map_intCast]
    simp only [b, Basis.reindex_apply, em, Matrix.of_apply, Function.comp_apply,
      integralBasis_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom]
    rfl
  have hh : (em e v).det = (P.det : ℂ) * (em e (integralBasis L ∘ s.symm)).det := by
    rw [he, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
    rfl
  rw [hh] at h ⊢
  have hp : P.det ≠ 0 := by intro hp; simp [hp] at h
  rw [norm_mul, mul_pow, det_discr, Complex.norm_intCast]
  apply le_mul_of_one_le_left (abs_nonneg _)
  exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hp)

def growth {d : ℕ} (z : Fin d → ℂ) : ℝ := 1 + ‖(Matrix.vandermonde z).det‖ ^ 2

theorem one_le_growth {d : ℕ} (z : Fin d → ℂ) : 1 ≤ growth z :=
  le_add_of_nonneg_right (sq_nonneg _)

/-- A fixed separable integral radical multiplies the root discriminant by
at most a constant depending only on its complex conjugates. -/
theorem disc_step [Algebra F L] {d : ℕ} {z : Fin d → ℂ} (hd : 0 < d)
    (hz : Function.Injective z) {x : L} (hx : IsIntegral ℤ x)
    (e : ((F →+* ℂ) × Fin d) ≃ (L →+* ℂ))
    (h1 : ∀ σ i y, e (σ,i) (algebraMap F L y) = σ y)
    (h2 : ∀ σ i, e (σ,i) x = z i)
    {B : ℝ} (hb : 1 ≤ B) (hF : |(discr F : ℝ)| ≤ B ^ finrank ℚ F) :
    |(discr L : ℝ)| ≤ (B * growth z) ^ finrank ℚ L := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let s : ι ≃ (F →+* ℂ) := Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_basis (integralBasis F), Embeddings.card])
  let v (i : ι × Fin d) : L := algebraMap F L (integralBasis F i.1) * x ^ i.2.val
  have hv (i) : IsIntegral ℤ (v i) := by
    refine IsIntegral.mul (IsIntegral.algebraMap ?_) (hx.pow _)
    rw [integralBasis_apply]
    exact (RingOfIntegers.basis F i.1).property
  let t := (s.prodCongr (Equiv.refl (Fin d))).trans e
  let M := em s (integralBasis F)
  have hM : ‖M.det‖ ^ 2 = |(discr F : ℝ)| := det_discr s (Equiv.refl ι)
  have hdet : M.det ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), eq_comm, abs_eq_zero] at hM
    exact discr_ne_zero F (by exact_mod_cast hM)
  have ht : em t v = Matrix.kroneckerMap (· * ·) M (Matrix.vandermonde z).transpose := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change e (s k,l) (_ * _) = s k (integralBasis F i) * z l ^ j.val
    rw [map_mul, map_pow, h1, h2]
  have hm : (em t v).det = M.det ^ d * (Matrix.vandermonde z).det ^ finrank ℚ F := by
    rw [ht, Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin,
      ← finrank_eq_card_basis (integralBasis F)]
  have hn : (em t v).det ≠ 0 := by
    rw [hm]
    exact mul_ne_zero (pow_ne_zero _ hdet) (pow_ne_zero _
      (Matrix.det_vandermonde_ne_zero_iff.mpr hz))
  have hdeg : finrank ℚ L = finrank ℚ F * d := by
    rw [← Embeddings.card L ℂ, ← Fintype.card_congr e, Fintype.card_prod, Embeddings.card,
      Fintype.card_fin]
  refine (disc_le t v hv hn).trans ?_
  rw [hm, norm_mul, mul_pow, norm_pow, norm_pow, pow_right_comm, hM,
    pow_right_comm _ (finrank ℚ F) 2, hdeg, mul_pow, pow_mul]
  have hb0 := zero_le_one.trans hb
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hF _) _ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (one_le_growth z) (Nat.le_mul_of_pos_right _ hd))

end
end MatrixCompletion.Nonadaptive.FrUnit
