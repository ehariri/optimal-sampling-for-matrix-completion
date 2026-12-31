import MatrixCompletion.FrUnitDisc

/-! # Adjoining integral radicals and enumerating their embeddings -/
namespace MatrixCompletion.Nonadaptive.FrUnit.Seed
noncomputable section
open Module NumberField Finset Classical Polynomial

def binom (F : Type) [Field F] (d : ℕ) (c : ℤ) : Polynomial F := X^d - C (c : F)

abbrev Ext (F : Type) [Field F] (d : ℕ) (c : ℤ) := AdjoinRoot (binom F d c)

variable {F : Type} [Field F] {d : ℕ} {c : ℤ}

theorem ext_hom {R : Type} [CommRing R] {φ ψ : Ext F d c →+* R}
    (h : ∀ x, φ (AdjoinRoot.of (binom F d c) x) = ψ (AdjoinRoot.of (binom F d c) x))
    (r : φ (AdjoinRoot.root (binom F d c)) = ψ (AdjoinRoot.root (binom F d c))) :
    φ = ψ := by
  have e : φ.comp (AdjoinRoot.mk (binom F d c)) = ψ.comp (AdjoinRoot.mk (binom F d c)) :=
    Polynomial.ringHom_ext h r
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun e p

theorem eval_binom {R : Type} [CommRing R] (i : F →+* R) (x : R) :
    eval₂ i x (binom F d c) = x^d - (c : R) := by
  rw [binom, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_intCast]

theorem irreducible (hd : d ∈ Icc 1 3) (h : ∀ x : F, x ^ d ≠ (c : F)) :
    Irreducible (binom F d c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rwa [binom, natDegree_X_pow_sub_C]
  intro x hx
  apply h x
  rwa [Polynomial.IsRoot, binom, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx

variable [hf : Fact (Irreducible (binom F d c))]

theorem root_pow : AdjoinRoot.root (binom F d c) ^ d = (c : Ext F d c) := by
  have h := AdjoinRoot.eval₂_root (binom F d c)
  rwa [eval_binom, sub_eq_zero] at h

variable [NumberField F]

instance numberField : NumberField (Ext F d c) := by
  letI : CharZero (Ext F d c) := Algebra.charZero_of_charZero F _
  letI : Module.Finite F (Ext F d c) := (AdjoinRoot.powerBasis hf.out.ne_zero).finite
  letI : FiniteDimensional ℚ (Ext F d c) := FiniteDimensional.trans ℚ F _
  exact ⟨⟩

theorem degree : finrank ℚ (Ext F d c) = finrank ℚ F * d := by
  rw [← finrank_mul_finrank ℚ F (Ext F d c),
    (AdjoinRoot.powerBasis hf.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim, binom,
    natDegree_X_pow_sub_C]

omit [NumberField F] in
theorem root_int (hd : 0 < d) : IsIntegral ℤ (AdjoinRoot.root (binom F d c)) := by
  refine ⟨X^d - C c, monic_X_pow_sub_C _ hd.ne', ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, algebraMap_int_eq, Int.coe_castRingHom,
    root_pow, sub_self]

structure Roots (d : ℕ) (c : ℤ) where
  z : Fin d → ℂ
  pow : ∀ j, z j ^ d = (c : ℂ)
  inj : Function.Injective z

variable (F)

def emb (u : Roots d c) (σ : F →+* ℂ) (j : Fin d) : Ext F d c →+* ℂ :=
  AdjoinRoot.lift σ (u.z j) (by rw [eval_binom, u.pow, sub_self])

variable {F}

omit [NumberField F] in
@[simp] theorem emb_of (u : Roots d c) (σ : F →+* ℂ) (j : Fin d) (x : F) :
    emb F u σ j (AdjoinRoot.of (binom F d c) x) = σ x :=
  AdjoinRoot.lift_of _

omit [NumberField F] in
@[simp] theorem emb_root (u : Roots d c) (σ : F →+* ℂ) (j : Fin d) :
    emb F u σ j (AdjoinRoot.root (binom F d c)) = u.z j :=
  AdjoinRoot.lift_root _

omit [NumberField F] in
theorem emb_inj (u : Roots d c) :
    Function.Injective (fun p : (F →+* ℂ) × Fin d => emb F u p.1 p.2) := by
  rintro ⟨σ,i⟩ ⟨φ,j⟩ h
  apply Prod.ext
  · apply RingHom.ext
    intro x
    simpa only [emb_of] using DFunLike.congr_fun h (AdjoinRoot.of (binom F d c) x)
  · apply u.inj
    simpa only [emb_root] using DFunLike.congr_fun h (AdjoinRoot.root (binom F d c))

theorem disc (u : Roots d c) (hd : 0 < d) {B : ℝ} (hb : 1 ≤ B)
    (hF : |(discr F : ℝ)| ≤ B ^ finrank ℚ F) :
    |(discr (Ext F d c) : ℝ)| ≤ (B * growth u.z) ^ finrank ℚ (Ext F d c) := by
  let e : ((F →+* ℂ) × Fin d) ≃ (Ext F d c →+* ℂ) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨emb_inj u, by rw [Fintype.card_prod, Embeddings.card, Embeddings.card, Fintype.card_fin,
        degree]⟩)
  exact disc_step hd u.inj (root_int hd) e (fun σ j x => emb_of u σ j x)
    (fun σ j => emb_root u σ j) hb hF

end
end MatrixCompletion.Nonadaptive.FrUnit.Seed
