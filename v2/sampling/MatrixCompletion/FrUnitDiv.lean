import Mathlib

/-! # An elementary bound for the number of ideal divisors -/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open NumberField Classical UniqueFactorizationMonoid Finset
variable {L : Type} [Field L] [NumberField L]

private theorem factors_cost {J : Ideal (𝓞 L)} (nz : J ≠ 0) :
    2 ^ (normalizedFactors J).card ≤ Ideal.absNorm J := by
  have h (P : Ideal (𝓞 L)) (hp : P ∈ normalizedFactors J) : 2 ≤ Ideal.absNorm P := by
    have prime := prime_of_normalized_factor P hp
    have one : Ideal.absNorm P ≠ 1 :=
      fun e => prime.not_unit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp e))
    have zero : Ideal.absNorm P ≠ 0 :=
      fun e => prime.ne_zero (Ideal.absNorm_eq_zero_iff.mp e)
    omega
  have prod := Multiset.prod_map_le_prod_map (s:=normalizedFactors J)
    (fun _ => 2) Ideal.absNorm h
  rw [Multiset.map_const',Multiset.prod_replicate,← map_multiset_prod,
    associated_iff_eq.mp (prod_normalizedFactors nz)] at prod
  exact prod

/-- The product of any submultiset of the prime factors is a divisor.
Counting submultisets with repetitions only increases the upper bound. -/
theorem divisor_count {J : Ideal (𝓞 L)} (nz : J ≠ 0) (D : Finset (Ideal (𝓞 L)))
    (dvd : ∀ I ∈ D, I ∣ J) : D.card ≤ Ideal.absNorm J := by
  have sub : D ⊆ ((normalizedFactors J).powerset.toFinset.image Multiset.prod) := by
    intro I hi
    have nonzero : I ≠ 0 := by
      intro eq
      have h := dvd I hi
      rw [eq,zero_dvd_iff] at h
      exact nz h
    exact mem_image.mpr ⟨normalizedFactors I, Multiset.mem_toFinset.mpr
      (Multiset.mem_powerset.mpr ((dvd_iff_normalizedFactors_le_normalizedFactors nonzero nz).mp
        (dvd I hi))),associated_iff_eq.mp (prod_normalizedFactors nonzero)⟩
  have le := ((card_le_card sub).trans card_image_le).trans (Multiset.toFinset_card_le _)
  rw [Multiset.card_powerset] at le
  exact le.trans (factors_cost nz)

end
end MatrixCompletion.Nonadaptive.FrUnit
