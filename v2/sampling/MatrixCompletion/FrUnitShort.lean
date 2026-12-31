import MatrixCompletion.FrUnitColors
import MatrixCompletion.FrUnitLog

/-! # Exponentially many short relative rotations -/

namespace MatrixCompletion.Nonadaptive.FrUnit.FieldData
noncomputable section
open NumberField NumberField.InfinitePlace Finset Classical
variable {f M : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ}
  {D : FieldData L f B}

namespace Boxes
variable (P : D.Boxes M)

private theorem log_mirror {s t} (eq : P.mirror s = P.mirror t)
    (w v : InfinitePlace L) (h : ∀ a, w (D.tau a : L) = v (a : L)) :
    Real.log (w (P.b s : L)) + Real.log (v (P.b s : L)) =
      Real.log (w (P.b t : L)) + Real.log (v (P.b t : L)) := by
  have both (x) : Real.log (w (P.mirror x : L)) =
      Real.log (w (P.b x : L)) + Real.log (v (P.b x : L)) := by
    rw [mirror,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,h,Real.log_mul
      (P.pos x w).ne' (P.pos x v).ne']
  rw [← both,← both,eq]

/-- Matching quantized errors make the log ratio of associated box
elements uniformly close to the difference of the prescribed targets. -/
theorem nearby (hB : 1 ≤ B) {s t} (eq : P.color s = P.color t) :
    ∃ x : D.lattice, ∀ i, |x.val i - 4*((t i).val - ((s i).val : ℝ))| < 1 := by
  have pair := congrArg Prod.fst eq
  have mir : P.mirror s = P.mirror t := congrArg Prod.fst pair
  have prin : P.principal s = P.principal t := congrArg Prod.snd pair
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp prin
  let U : UnitVec L := Additive.ofMul u
  have adjust (w : InfinitePlace L) : Real.log (w (P.b t : L)) =
      Real.log (w (P.b s : L)) + Real.log (w (algebraMap (𝓞 L) L u.val)) := by
    rw [← hu,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,Real.log_mul (P.pos s w).ne'
      (NumberField.Units.pos_at_place u w).ne']
  have mem : U ∈ D.relative := by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · funext i
      change Real.log (D.fixed i (algebraMap (𝓞 L) L u.val)) = 0
      linarith only [P.log_mirror mir (D.fixed i) (D.fixed i) (D.fix i),adjust (D.fixed i)]
    · funext i
      change Real.log (D.plus i (algebraMap (𝓞 L) L u.val)) +
        Real.log (D.minus i (algebraMap (𝓞 L) L u.val)) = 0
      linarith only [P.log_mirror mir (D.plus i) (D.minus i) (D.forward i),adjust (D.plus i),
        adjust (D.minus i)]
  let z : D.relative := ⟨U,mem⟩
  refine ⟨⟨D.coords z,z,rfl⟩,?_⟩
  intro i
  have h := P.close hB (congrArg Prod.snd eq) (D.plus i)
  unfold slack at h
  rw [D.target_plus,D.target_plus,adjust] at h
  change |Real.log (D.plus i (algebraMap (𝓞 L) L u.val)) - _| < 1
  convert h using 2
  ring

private theorem distinct {s t u : Fin f → Fin M} {x : Fin f → ℝ}
    (ht : ∀ i, |x i - 4*((t i).val - ((s i).val : ℝ))| < 1)
    (hu : ∀ i, |x i - 4*((u i).val - ((s i).val : ℝ))| < 1) : t = u := by
  funext i
  apply Fin.ext
  have t₁ := abs_lt.mp (ht i)
  have u₁ := abs_lt.mp (hu i)
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|g
  · have gap : ((t i).val : ℝ) + 1 ≤ (u i).val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith only [gap,t₁.1,u₁.2,t₁.2,u₁.1]
  · have gap : ((u i).val : ℝ) + 1 ≤ (t i).val := by exact_mod_cast Nat.succ_le_of_lt g
    linarith only [gap,t₁.1,u₁.2,t₁.2,u₁.1]

include P in
theorem extract (hB : 1 ≤ B) (hM : 2*sizeBase B ≤ M) (pM : 0 < M) :
    ∃ A : Finset D.lattice, 2^f ≤ A.card ∧ ∀ x ∈ A, ∀ i, |x.val i| ≤ 4*M+1 := by
  obtain ⟨T,size,same⟩ := P.large_color hB hM pM
  obtain ⟨s,hs⟩ := card_pos.mp ((by positivity : 0 < 2^f).trans_le size)
  choose z hz using fun t : T => P.nearby hB (same _ hs _ t.property)
  have inj : Function.Injective z := by
    intro t u h
    have h' := hz t
    rw [h] at h'
    exact Subtype.ext (distinct h' (hz u))
  refine ⟨univ.image z,?_,?_⟩
  · rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  intro x hx i
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  have b := abs_lt.mp (hz t i)
  have hi : ((t.val i).val : ℝ) ≤ M := Nat.cast_le.mpr (t.val i).isLt.le
  have lo : ((s i).val : ℝ) ≤ M := Nat.cast_le.mpr (s i).isLt.le
  rw [abs_le]
  constructor <;> linarith only [hi,lo,b.1,b.2,Nat.cast_nonneg (α:=ℝ) (s i).val,
    Nat.cast_nonneg (α:=ℝ) (t.val i).val]

end Boxes

def shiftRadius (B : ℝ) : ℝ := 4 * ((2 * Boxes.sizeBase B + 1 : ℕ) : ℝ) + 1

theorem radius_ge (B : ℝ) : 1 ≤ shiftRadius B := by unfold shiftRadius; simp; positivity

theorem many (D : FieldData L f B) (hB : 1 ≤ B) :
    ∃ A : Finset D.lattice, 2^f ≤ A.card ∧ ∀ x ∈ A, ∀ i, |x.val i| ≤ shiftRadius B := by
  obtain ⟨P⟩ := D.boxes hB (2*Boxes.sizeBase B+1)
  exact P.extract hB (Nat.le_succ _) (Nat.succ_pos _)

end
end MatrixCompletion.Nonadaptive.FrUnit.FieldData
