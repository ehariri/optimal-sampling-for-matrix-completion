import MatrixCompletion.FrUnitTower

/-! # A multiplicative section of the relative log lattice -/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open Module NumberField NumberField.InfinitePlace Finset Classical
variable {f : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ}

/-- A subgroup of a finitely generated abelian group has a section
to any torsion-free image, after restriction to the image. -/
private theorem splitting {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    {S : Submodule ℤ A} (p : S →ₗ[ℤ] (Fin f → ℝ)) :
    ∃ j : LinearMap.range p →ₗ[ℤ] S, p.rangeRestrict.comp j = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective p.rangeRestrict p.range_rangeRestrict

abbrev UnitVec (L : Type) [Field L] := Additive (𝓞 L)ˣ

def logVec (w : Fin f → InfinitePlace L) : UnitVec L →ₗ[ℤ] (Fin f → ℝ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun u i => Real.log (w i (algebraMap (𝓞 L) L u.toMul.val))
    map_zero' := by
      funext i
      change Real.log (w i (algebraMap (𝓞 L) L ((1 : (𝓞 L)ˣ).val))) = 0
      rw [NumberField.Units.coe_one,map_one,Real.log_one]
    map_add' := by
      intro u v
      funext i
      change Real.log (w i (algebraMap (𝓞 L) L (u.toMul * v.toMul).val)) =
        Real.log (w i (algebraMap (𝓞 L) L u.toMul.val)) +
        Real.log (w i (algebraMap (𝓞 L) L v.toMul.val))
      rw [NumberField.Units.coe_mul,map_mul,Real.log_mul
        (NumberField.Units.pos_at_place _ _).ne' (NumberField.Units.pos_at_place _ _).ne'] }

namespace FieldData
variable (D : FieldData L f B)

def relative : Submodule ℤ (UnitVec L) :=
  LinearMap.ker ((logVec D.fixed).prod (logVec D.plus + logVec D.minus))

def coords : D.relative →ₗ[ℤ] (Fin f → ℝ) :=
  (logVec D.plus).comp D.relative.subtype

abbrev lattice : AddSubgroup (Fin f → ℝ) := (LinearMap.range D.coords).toAddSubgroup

private theorem lift_exists :
    ∃ j : LinearMap.range D.coords →ₗ[ℤ] D.relative,
      D.coords.rangeRestrict.comp j = LinearMap.id :=
  splitting D.coords

def lift : LinearMap.range D.coords →ₗ[ℤ] D.relative := D.lift_exists.choose

theorem left (x : D.lattice) : D.coords (D.lift x) = x.val :=
  congrArg Subtype.val (LinearMap.congr_fun D.lift_exists.choose_spec x)

def value (x : D.lattice) : 𝓞 L := (D.lift x).val.toMul.val

theorem value_inj : Function.Injective D.value := by
  intro x y h
  have eq : D.lift x = D.lift y :=
    Subtype.ext (Additive.toMul.injective (Units.ext h))
  exact Subtype.ext ((D.left x).symm.trans ((congrArg D.coords eq).trans (D.left y)))

theorem value_mul (x y : D.lattice) : D.value (x+y) = D.value x * D.value y := by
  unfold value
  rw [show D.lift (x+y) = D.lift x + D.lift y from map_add D.lift x y]
  rfl

theorem value_pos (x : D.lattice) (w : InfinitePlace L) : 0 < w (D.value x : L) :=
  NumberField.Units.pos_at_place _ _

theorem value_fixed (x : D.lattice) (i : Fin f) : D.fixed i (D.value x : L) = 1 := by
  have h := LinearMap.mem_ker.mp (D.lift x).property
  have zero : Real.log (D.fixed i (D.value x : L)) = 0 :=
    congrFun (congrArg Prod.fst h) i
  rw [← Real.exp_log (D.value_pos x _),zero,Real.exp_zero]

theorem value_bound {R : ℝ} (x : D.lattice) (hx : ∀ i, |x.val i| ≤ R)
    (rp : 0 ≤ R) (w : InfinitePlace L) : w (D.value x : L) ≤ Real.exp R := by
  have h := LinearMap.mem_ker.mp (D.lift x).property
  have plus (i : Fin f) : Real.log (D.plus i (D.value x : L)) = x.val i := congrFun (D.left x) i
  obtain ⟨s,rfl⟩ := D.index.surjective w
  rcases s with i|i|i
  · exact (D.value_fixed x i).trans_le (Real.one_le_exp_iff.mpr rp)
  · exact (Real.log_le_iff_le_exp (D.value_pos x _)).mp ((plus i).trans_le (abs_le.mp (hx i)).2)
  · have hsum : Real.log (D.plus i (D.value x : L)) + Real.log (D.minus i (D.value x : L)) = 0 :=
      congrFun (congrArg Prod.snd h) i
    apply (Real.log_le_iff_le_exp (D.value_pos x _)).mp
    change Real.log (D.minus i (D.value x : L)) ≤ R
    linarith only [hsum,plus i,(abs_le.mp (hx i)).1]

theorem finite (R : ℝ) : {x : D.lattice | ∀ i, |x.val i| ≤ R}.Finite := by
  by_contra inf
  let B := (⌊4*Real.exp |R|⌋₊+1)^2
  obtain ⟨A,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf
    (B ^ Fintype.card (InfinitePlace L) + 1)
  have h := pack (R:=Real.exp |R|) (A.image D.value) (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact D.value_bound x (fun i => (sub hx i).trans (le_abs_self _)) (abs_nonneg R))
  rw [card_image_of_injective _ D.value_inj,card] at h
  exact Nat.not_succ_le_self _ h

end FieldData
end
end MatrixCompletion.Nonadaptive.FrUnit
