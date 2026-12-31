import MatrixCompletion.FrUnitDiv
import MatrixCompletion.FrUnitBits

/-! # Pigeonholing a common ideal without a zeta-function estimate

The product of each box element with its image under the field symmetry
has bounded house. For a fixed product the principal ideals are among
the divisors of a single ideal of bounded norm.
-/

namespace MatrixCompletion.Nonadaptive.FrUnit.FieldData.Boxes
noncomputable section
open NumberField NumberField.InfinitePlace Finset Classical
variable {f M : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ}
  {D : FieldData L f B} (P : D.Boxes M)

def mirror (t : Fin f → Fin M) := P.b t * D.tau (P.b t)

theorem mirror_nz (t : Fin f → Fin M) : P.mirror t ≠ 0 :=
  mul_ne_zero (P.nz t) (fun h => P.nz t (D.tau.injective (h.trans (map_zero D.tau).symm)))

theorem mirror_bound (t : Fin f → Fin M) (w : InfinitePlace L) :
    w (P.mirror t : L) ≤ (4*B)^2 := by
  have mult (u v : InfinitePlace L) (eq : D.target t u + D.target t v = 0) :
      u (P.b t : L) * v (P.b t : L) ≤ (4*B)^2 := by
    apply le_trans (mul_le_mul (P.bound t u).le (P.bound t v).le (P.pos t v).le
      ((P.pos t u).le.trans (P.bound t u).le))
    rw [mul_mul_mul_comm,← Real.exp_add,eq,Real.exp_zero,mul_one,pow_two]
  rw [mirror,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
  obtain ⟨x,rfl⟩ := D.index.surjective w
  rcases x with i|i|i
  · rw [D.fix]
    exact mult (D.fixed i) (D.fixed i) (by simp)
  · rw [D.forward]
    exact mult (D.plus i) (D.minus i) (by simp)
  · rw [D.backward]
    exact mult (D.minus i) (D.plus i) (by simp)

def principal (t : Fin f → Fin M) : Ideal (𝓞 L) := Ideal.span {P.b t}

def idealBase (B : ℝ) := ⌈(4*B)^2⌉₊ ^ 6
def mirrorBase (B : ℝ) := (⌊4*(4*B)^2⌋₊+1)^6

theorem pair_count : (univ.image fun t => (P.mirror t,P.principal t)).card ≤
    (idealBase B)^f * (mirrorBase B)^f := by
  let Q := univ.image fun t => (P.mirror t,P.principal t)
  let T := univ.image P.mirror
  have fst : ∀ x ∈ Q, Prod.fst x ∈ T := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ ht
  have size : T.card ≤ (mirrorBase B)^f := by
    have h := pack (R:=(4*B)^2) T (by
      intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact P.mirror_bound t)
    rw [D.card,← pow_mul] at h
    rw [mirrorBase,← pow_mul]
    convert h using 2
    ring
  apply le_trans _ (Nat.mul_le_mul_left _ size)
  apply card_le_mul_card_image_of_maps_to fst
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  let J := Ideal.span {P.mirror t}
  have nz : J ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (P.mirror_nz t)
  have cost : Ideal.absNorm J ≤ (idealBase B)^f := by
    rw [idealBase,← pow_mul,← D.degree,← Nat.cast_le (α:=ℝ),Nat.cast_pow]
    exact (absNorm_le (P.mirror_bound t)).trans
      (pow_le_pow_left₀ (sq_nonneg _) (Nat.le_ceil _) _)
  let F := Q.filter fun x => x.1 = P.mirror t
  have inj : Set.InjOn Prod.snd (F : Set (𝓞 L × Ideal (𝓞 L))) := by
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  change F.card ≤ _
  rw [← card_image_of_injOn inj]
  apply le_trans _ cost
  apply divisor_count nz
  intro I hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨inQ,eq⟩ := mem_filter.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp inQ
  change P.mirror s = P.mirror t at eq
  change P.principal s ∣ Ideal.span {P.mirror t}
  rw [← eq,mirror,← Ideal.span_singleton_mul_span_singleton]
  exact dvd_mul_right _ _

def color (t : Fin f → Fin M) := ((P.mirror t,P.principal t),P.code t)
def sizeBase (B : ℝ) := idealBase B * mirrorBase B * errorBase B

theorem color_count (hB : 1 ≤ B) : (univ.image P.color).card ≤ (sizeBase B)^f := by
  have sub : univ.image P.color ⊆
      (univ.image fun t => (P.mirror t,P.principal t)) ×ˢ (univ.image P.code) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
  apply le_trans (card_le_card sub)
  rw [card_product,sizeBase,mul_pow,mul_pow]
  exact Nat.mul_le_mul P.pair_count (P.code_count hB)

theorem large_color (hB : 1 ≤ B) (hM : 2 * sizeBase B ≤ M) (pM : 0 < M) :
    ∃ T : Finset (Fin f → Fin M), 2^f ≤ T.card ∧
      ∀ s ∈ T, ∀ t ∈ T, P.color s = P.color t := by
  letI : NeZero M := ⟨pM.ne'⟩
  have h : (univ.image P.color).card * 2^f ≤ (univ : Finset (Fin f → Fin M)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_comm]
    apply (Nat.mul_le_mul_left _ (P.color_count hB)).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hM f
  obtain ⟨z,_,hz⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun t ht => mem_image_of_mem P.color ht) (univ_nonempty.image _) h
  exact ⟨_,hz,fun _ hs _ ht => (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩

end
end MatrixCompletion.Nonadaptive.FrUnit.FieldData.Boxes
