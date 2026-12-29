import MatrixCompletion.FrUnitCubic

/-! # Complex places and the involution on the sextic extension -/

namespace MatrixCompletion.Nonadaptive.FrUnit.Seed
noncomputable section
open Module NumberField NumberField.InfinitePlace Finset Classical
open scoped ComplexConjugate

abbrev K (F : Type) [Field F] := Ext F 3 2
abbrev L (F : Type) [Field F] [NumberField F] [IsTotallyReal F] := Ext (K F) 2 (-1)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

private def flip (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : L F →+* L F :=
  AdjoinRoot.lift (AdjoinRoot.of (binom (K F) 2 (-1)))
    (-AdjoinRoot.root (binom (K F) 2 (-1))) (by rw [eval_binom, neg_sq, root_pow, sub_self])

private theorem flip_of (x : K F) :
    flip F (AdjoinRoot.of (binom (K F) 2 (-1)) x) = AdjoinRoot.of (binom (K F) 2 (-1)) x :=
  AdjoinRoot.lift_of _

private theorem flip_root :
    flip F (AdjoinRoot.root (binom (K F) 2 (-1))) = -AdjoinRoot.root (binom (K F) 2 (-1)) :=
  AdjoinRoot.lift_root _

private theorem flip_twice : (flip F).comp (flip F) = RingHom.id (L F) := by
  apply ext_hom
  · intro x
    rw [RingHom.comp_apply, flip_of, flip_of, RingHom.id_apply]
  · rw [RingHom.comp_apply, flip_root, map_neg, flip_root, neg_neg, RingHom.id_apply]

def involution (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : 𝓞 (L F) ≃+* 𝓞 (L F) :=
  let e : L F ≃+* L F := RingEquiv.ofHomInv (flip F) (flip F) flip_twice flip_twice
  let a : L F ≃ₐ[ℤ] L F := AlgEquiv.ofRingEquiv (f:=e) (by simp)
  a.mapIntegralClosure.toRingEquiv

private def rep (σ : F →+* ℂ) (j : Fin 3) : L F →+* ℂ :=
  emb (K F) quad (emb F cubic σ j) 0

private theorem action (σ : F →+* ℂ) (j : Fin 3) :
    (rep σ j).comp (flip F) = ComplexEmbedding.conjugate (rep σ (swap j)) := by
  apply ext_hom
  · intro x
    rw [RingHom.comp_apply, flip_of, ComplexEmbedding.conjugate_coe_eq]
    simp only [rep, emb_of]
    rw [← conj_emb, starRingEnd_self_apply]
  · rw [RingHom.comp_apply, flip_root, map_neg, ComplexEmbedding.conjugate_coe_eq]
    simp only [rep, emb_root]
    exact Complex.conj_I.symm

private theorem place_action (σ : F →+* ℂ) (j : Fin 3) (x : 𝓞 (L F)) :
    InfinitePlace.mk (rep σ j) (involution F x : L F) =
      InfinitePlace.mk (rep σ (swap j)) (x : L F) := by
  change ‖(rep σ j).comp (flip F) (x : L F)‖ = ‖rep σ (swap j) (x : L F)‖
  rw [action, ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]

private theorem all_complex (w : InfinitePlace (L F)) : w.mult = 2 := by
  suffices w.IsComplex from mult_isComplex ⟨w, this⟩
  apply isComplex_iff.mpr
  intro h
  let x := AdjoinRoot.root (binom (K F) 2 (-1))
  have hx : conj (w.embedding x) = w.embedding x :=
    DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp h) x
  obtain ⟨y, hy⟩ := Complex.conj_eq_iff_real.mp hx
  have hy2 : y ^ 2 = -1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← hy, ← map_pow, root_pow, map_intCast]
    norm_num
  nlinarith [sq_nonneg y]

private def places (p : (F →+* ℂ) × Fin 3) : InfinitePlace (L F) :=
  InfinitePlace.mk (rep p.1 p.2)

private theorem places_inj : Function.Injective (places (F:=F)) := by
  rintro ⟨σ,i⟩ ⟨φ,j⟩ h
  rcases mk_eq_iff.mp h with e | e
  · apply emb_inj cubic
    apply RingHom.ext
    intro x
    simpa only [rep, emb_of] using DFunLike.congr_fun e (AdjoinRoot.of (binom (K F) 2 (-1)) x)
  · have t := DFunLike.congr_fun e (AdjoinRoot.root (binom (K F) 2 (-1)))
    rw [ComplexEmbedding.conjugate_coe_eq] at t
    simp only [rep, emb_root] at t
    have hi := congrArg Complex.im (show conj Complex.I = Complex.I from t)
    norm_num at hi

private def triples (α : Type) : (α ⊕ α ⊕ α) → α × Fin 3
  | .inl i => (i,0)
  | .inr (.inl i) => (i,1)
  | .inr (.inr i) => (i,2)

private theorem triples_inj (α : Type) : Function.Injective (triples α) := by
  rintro (i|i|i) (j|j|j) h <;> simp [triples] at h ⊢ <;> exact h

def indexes (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ≃ InfinitePlace (L F) :=
  let e := (Fintype.equivFinOfCardEq (Embeddings.card F ℂ)).symm
  Equiv.ofBijective (places ∘ (e.prodCongr (Equiv.refl _)) ∘ triples _)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨places_inj.comp ((e.prodCongr (Equiv.refl _)).injective.comp (triples_inj _)), by
        have h : (∑ w : InfinitePlace (L F), w.mult) = finrank ℚ (L F) :=
          InfinitePlace.sum_mult_eq
        simp only [all_complex, sum_const, card_univ, smul_eq_mul] at h
        rw [degree, degree] at h
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega⟩)

/-- The field constructed from a totally real base by adjoining ∛2 and i. -/
def data {B : ℝ} (hB : 1 ≤ B) (hF : |(discr F : ℝ)| ≤ B ^ finrank ℚ F) :
    FieldData (L F) (finrank ℚ F) (B * growth cubic.z * growth quad.z) where
  disc := disc quad (by decide) (one_le_mul_of_one_le_of_one_le hB (one_le_growth _))
    (disc cubic (by decide) hB hF)
  complex := all_complex
  index := indexes F
  tau := involution F
  fix i a := place_action ((Fintype.equivFinOfCardEq (Embeddings.card F ℂ)).symm i) 0 a
  forward i a := place_action ((Fintype.equivFinOfCardEq (Embeddings.card F ℂ)).symm i) 1 a
  backward i a := place_action ((Fintype.equivFinOfCardEq (Embeddings.card F ℂ)).symm i) 2 a

end
end MatrixCompletion.Nonadaptive.FrUnit.Seed
