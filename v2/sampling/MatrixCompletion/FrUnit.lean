import MatrixCompletion.FrUnitShort
import MatrixCompletion.FrUnitBase

/-! # Rotation supply from the number-field tower -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Module NumberField NumberField.InfinitePlace Finset Classical

namespace FrUnit.FieldData
variable {f : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ} (D : FieldData L f B)

def phase (j : Fin f) (x : D.lattice) : ℂ := (D.fixed j).embedding (D.value x : L)

theorem phase_norm (j : Fin f) (x : D.lattice) : ‖D.phase j x‖ = 1 := by
  rw [phase,norm_embedding_eq,D.value_fixed]

theorem phase_inj (j : Fin f) : Function.Injective (D.phase j) := by
  intro x y eq
  exact D.value_inj (IsFractionRing.injective (𝓞 L) L ((D.fixed j).embedding.injective eq))

theorem phase_mul (j : Fin f) (x y : D.lattice) : D.phase j (x+y) = D.phase j x * D.phase j y := by
  simp only [phase,value_mul,RingOfIntegers.coe_eq_algebraMap,map_mul]

private theorem pack_cost (s : ℕ) {H : ℝ} (h : 1 ≤ H) :
    (5 * (((s:ℝ)+1)*Real.exp (4*H)))^(2*(3*f)) ≤
    Real.exp (48*f*(H+Real.log ((s:ℝ)+1))) := by
  have lg := Real.log_nonneg (show (1:ℝ) ≤ s+1 by simp)
  have e : 5 * (((s:ℝ)+1)*Real.exp (4*H)) ≤
      Real.exp (8*(H+Real.log ((s:ℝ)+1))) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_exp]
    linarith only [lg,h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  apply le_trans (pow_le_pow_left₀ (by positivity) e _)
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem phase_count (j : Fin f) (s : ℕ) {H : ℝ} (h : 1 ≤ H)
    (F : Finset (Fin s → D.lattice)) (small : ∀ x ∈ F, ∀ k i, |(x k).val i| ≤ 2*H) :
    ((F.image fun x => ∑ k, (D.phase j (x k))^2).card : ℝ) ≤
      Real.exp (48*f*(H+Real.log ((s:ℝ)+1))) := by
  let sumSq (x : Fin s → D.lattice) := ∑ k, (D.value (x k))^2
  let emb : 𝓞 L →+* ℂ := (D.fixed j).embedding.comp (algebraMap (𝓞 L) L)
  have eq : (fun x : Fin s → D.lattice => ∑ k, (D.phase j (x k))^2) = emb ∘ sumSq := by
    funext x
    simp only [Function.comp_apply,sumSq,phase,map_sum,map_pow]
    rfl
  rw [eq,← image_image]
  apply le_trans (Nat.cast_le.mpr card_image_le)
  have hh := zero_lt_one.trans_le h
  let R := ((s:ℝ)+1)*Real.exp (4*H)
  have rp : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by simp)
    (Real.one_le_exp_iff.mpr (by positivity))
  have bnd : ∀ a ∈ F.image sumSq, ∀ w : InfinitePlace L, w (a : L) ≤ R := by
    intro a ha w
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    unfold sumSq
    rw [← norm_embedding_eq,RingOfIntegers.coe_eq_algebraMap,map_sum,map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k : Fin s, Real.exp (4*H) := by
        apply sum_le_sum
        intro k _
        rw [map_pow,map_pow,norm_pow,norm_embedding_eq]
        have b := D.value_bound (x k) (small x hx k) (by positivity) w
        apply le_trans (pow_le_pow_left₀ (apply_nonneg _ _) b 2)
        rw [← Real.exp_nat_mul]
        apply le_of_eq
        congr 1
        push_cast
        ring
      _ ≤ R := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by simp) (Real.exp_pos _).le
  have p := packed_real rp (F.image sumSq) bnd
  rw [D.card] at p
  exact p.trans (pack_cost s h)

/-- The first real-place block furnishes an embedding with unit modulus. -/
def rotations (hB : 1 ≤ B) (hf : 0 < f) : FrRotations f (shiftRadius B) 48 where
  Λ := D.lattice
  finite := D.finite
  a := D.phase ⟨0,hf⟩
  inj := D.phase_inj _
  mul := D.phase_mul _
  norm := D.phase_norm _
  short := D.many hB
  count := D.phase_count _

end FrUnit.FieldData

/-- The sole arithmetic premise is the existence of a field family
of unbounded degree with the specified places and discriminant bound. -/
theorem tower_rotations (tower : FrUnit.Tower) :
    ∃ Δ C : ℝ, 1 ≤ Δ ∧ 1 ≤ C ∧ ∀ N : ℕ, ∃ f : ℕ, N ≤ f ∧ Nonempty (FrRotations f Δ C) := by
  obtain ⟨B,hB,fields⟩ := tower
  refine ⟨_,48,FrUnit.FieldData.radius_ge B,by norm_num,?_⟩
  intro N
  obtain ⟨f,hf,L,field,num,⟨D⟩⟩ := fields (N+1)
  exact ⟨f,by omega,⟨D.rotations hB (by omega)⟩⟩

end
end MatrixCompletion.Nonadaptive
