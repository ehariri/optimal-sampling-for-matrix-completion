import MatrixCompletion.FrUnitSeed

/-! # The cubic factor and its signature over a totally real base -/

namespace MatrixCompletion.Nonadaptive.FrUnit.Seed
noncomputable section
open Module NumberField Finset Classical
open scoped ComplexConjugate

private def a : ℝ := (2:ℝ) ^ ((3:ℝ)⁻¹)
private theorem a_cube : a ^ 3 = 2 := by
  simpa [a] using Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 2) (by decide : 3 ≠ 0)

private theorem a_irr : Irrational a := by
  refine irrational_nrt_of_n_not_dvd_multiplicity 3 (m := 2) (by decide) 2 ?_ ?_
  · norm_num [a_cube]
  · norm_num [multiplicity_self]

private def ω : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
private theorem ω_cube : ω ^ 3 = 1 := by
  have h : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext <;> simp [ω, sq] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linear_combination (ω - 1) * h

private def ζ : Fin 3 → ℂ := ![1, ω, conj ω]

private theorem ζ_inj : Function.Injective ζ := by
  intro i j h
  have hi := congrArg Complex.im h
  have hp := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 3)
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [ζ, ω] at hi
  all_goals linarith

def cubic : Roots 3 2 where
  z j := (a : ℂ) * ζ j
  pow j := by
    have hz : ζ j ^ 3 = 1 := by
      fin_cases j
      · simp [ζ]
      · exact ω_cube
      · exact (map_pow (starRingEnd ℂ) ω 3).symm.trans
          ((congrArg (starRingEnd ℂ) ω_cube).trans (map_one _))
    rw [mul_pow, ← Complex.ofReal_pow, a_cube, hz]
    norm_num
  inj := fun _ _ h => ζ_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by unfold a; positivity) : (a : ℂ) ≠ 0) h)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem is_real (σ : F →+* ℂ) (x : F) : conj (σ x) = σ x := by
  have h := IsTotallyReal.isReal (InfinitePlace.mk σ)
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at h
  exact DFunLike.congr_fun h x

/-- An element whose cube is 2 would have identical real values at every
embedding, so its normalized trace would be the irrational real cube root. -/
instance cubic_irr : Fact (Irreducible (binom F 3 2)) := by
  refine ⟨irreducible (by decide) ?_⟩
  intro x hx
  have he (σ : F →ₐ[ℚ] ℂ) : σ x = (a:ℂ) := by
    obtain ⟨y, hy⟩ := Complex.conj_eq_iff_real.mp (is_real σ.toRingHom x)
    change σ x = (y:ℂ) at hy
    rw [hy]
    congr 1
    apply Odd.pow_injective (by decide : Odd 3)
    apply Complex.ofReal_injective
    change ((y ^ 3 : ℝ) : ℂ) = ((a ^ 3 : ℝ) : ℂ)
    rw [a_cube, Complex.ofReal_pow, ← hy, ← map_pow, hx, map_intCast]
    norm_num
  have htr := trace_eq_sum_embeddings (K:=ℚ) ℂ (x:=x)
  simp only [he, sum_const, card_univ, AlgHom.card, nsmul_eq_mul] at htr
  apply a_irr.ne_rat (Algebra.trace ℚ F x / finrank ℚ F)
  apply Complex.ofReal_injective
  push_cast
  apply (eq_div_iff (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=F)).ne')).mpr
  rw [mul_comm]
  exact htr.symm

def swap : Fin 3 → Fin 3 := ![0, 2, 1]

theorem conj_cubic (j : Fin 3) : conj (cubic.z j) = cubic.z (swap j) := by
  fin_cases j <;> simp [cubic, ζ, swap]

theorem conj_emb (σ : F →+* ℂ) (j : Fin 3) (x : Ext F 3 2) :
    conj (emb F cubic σ j x) = emb F cubic σ (swap j) x := by
  have h : ComplexEmbedding.conjugate (emb F cubic σ j) = emb F cubic σ (swap j) := by
    apply ext_hom
    · intro y
      rw [ComplexEmbedding.conjugate_coe_eq, emb_of, emb_of, is_real]
    · rw [ComplexEmbedding.conjugate_coe_eq, emb_root, emb_root, conj_cubic]
  exact DFunLike.congr_fun h x

instance quad_irr : Fact (Irreducible (binom (Ext F 3 2) 2 (-1))) := by
  refine ⟨irreducible (by decide) ?_⟩
  intro x hx
  have hcard : 0 < Fintype.card (F →+* ℂ) := by rw [Embeddings.card]; exact finrank_pos
  let σ := Classical.choice (Fintype.card_pos_iff.mp hcard)
  obtain ⟨y, hy⟩ := Complex.conj_eq_iff_real.mp
    (show conj (emb F cubic σ 0 x) = emb F cubic σ 0 x from conj_emb σ 0 x)
  have he : y ^ 2 = -1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← hy, ← map_pow, hx, map_intCast]
    norm_num
  nlinarith [sq_nonneg y]

def quad : Roots 2 (-1) where
  z := ![Complex.I, -Complex.I]
  pow j := by fin_cases j <;> norm_num [Complex.I_sq]
  inj := by
    intro i j h
    have him := congrArg Complex.im h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals norm_num at him

end
end MatrixCompletion.Nonadaptive.FrUnit.Seed
