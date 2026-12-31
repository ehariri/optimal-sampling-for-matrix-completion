import Fast.LowerProbRatio
import Fast.MaskAverage

/-!
# Omission probabilities on the two sampling laws

Both laws here are the finite averages used in the recovery theorem.
Conditioning a uniform sample on missing one set can only decrease
its chance of missing another disjoint set. Bernoulli omissions on
disjoint sets factor exactly.
-/

open Finset
open scoped Classical
noncomputable section
namespace Fast.LowerBound

structure Law (I : Type*) [Fintype I] where
  w : Finset I → ℝ
  nonneg : ∀ Ω, 0 ≤ w Ω
  total : ∑ Ω, w Ω = 1

namespace Law

variable {I : Type*} [Fintype I] {p : ℝ} {m : ℕ}

def avg (P : Law I) (f : Finset I → ℝ) := ∑ Ω, P.w Ω * f Ω

def miss [DecidableEq I] (P : Law I) (B : Finset I) := ∑ Ω, if Disjoint Ω B then P.w Ω else 0

def Negative [DecidableEq I] (P : Law I) : Prop :=
  ∀ A B : Finset I, Disjoint A B → P.miss (A ∪ B) ≤ P.miss A * P.miss B

def bern (I : Type*) [Fintype I] (hp : 0 ≤ p) (hp' : p ≤ 1) : Law I where
  w := MaskAverage.weight p
  nonneg := MaskAverage.weight_nonneg hp hp'
  total := by
    exact MaskAverage.total_mass p

def uniform (I : Type*) [Fintype I] (hm : m ≤ Fintype.card I) : Law I where
  w Ω := if Ω.card = m then 1 / ((Fintype.card I).choose m : ℝ) else 0
  nonneg := fun _ => by split <;> positivity
  total := by
    have hc : 0 < ((Fintype.card I).choose m:ℝ) := by exact_mod_cast Nat.choose_pos hm
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have he : (univ.filter (fun Ω : Finset I => Ω.card = m)) = powersetCard m univ := by
      ext Ω; simp
    rw [he,card_powersetCard,card_univ]
    field_simp

theorem avg_bern (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset I → ℝ) :
    (bern I hp hp').avg f = MaskAverage.bernoulli p f := rfl

theorem avg_uniform (hm : m ≤ Fintype.card I) (f : Finset I → ℝ) :
    (uniform I hm).avg f = MaskAverage.fixed m f := by
  simp only [avg,uniform,ite_mul,zero_mul,← sum_filter]
  have he : (univ.filter (fun Ω : Finset I => Ω.card = m)) = powersetCard m univ := by
    ext Ω; simp
  rw [he,← mul_sum,MaskAverage.fixed]
  ring

variable [DecidableEq I]

theorem miss_uniform (hm : m ≤ Fintype.card I) (B : Finset I) :
    (uniform I hm).miss B = ratio (Fintype.card I) m B.card := by
  simp only [miss,uniform,← ite_and,← sum_filter]
  have he : (univ.filter (fun Ω : Finset I => Disjoint Ω B ∧ Ω.card = m)) =
      powersetCard m (univ \ B) := by
    ext Ω
    simp [Finset.subset_sdiff]
  rw [he,sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,ratio]
  ring

theorem negative_uniform (hm : m ≤ Fintype.card I) : (uniform I hm).Negative := by
  intro A B h
  rw [miss_uniform,miss_uniform,miss_uniform,card_union_of_disjoint h]
  exact ratio_pair ..

theorem miss_bern (hp : 0 ≤ p) (hp' : p ≤ 1) (B : Finset I) :
    (bern I hp hp').miss B = (1-p)^B.card := by
  let S := univ \ B
  have he : univ.filter (fun Ω : Finset I => Disjoint Ω B) = S.powerset := by
    ext Ω; simp [S,Finset.subset_sdiff]
  have hc : S.card + B.card = Fintype.card I := by
    rw [← card_univ, Finset.card_sdiff_add_card_eq_card (subset_univ _)]
  have hsum : ∑ Ω ∈ S.powerset, p^Ω.card * (1-p)^(S.card - Ω.card) = 1 := by
    rw [sum_powerset]
    calc
      _ = ∑ i ∈ range (S.card+1), p^i * (1-p)^(S.card-i) * (S.card.choose i : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl (g := fun _ => p^i*(1-p)^(S.card-i))
            (fun Ω hΩ => by rw [(mem_powersetCard.mp hΩ).2]),
          sum_const, nsmul_eq_mul,card_powersetCard,mul_comm]
      _ = _ := by rw [← add_pow]; simp
  simp only [miss,bern,← sum_filter,he,MaskAverage.weight]
  calc
    _ = ∑ Ω ∈ S.powerset, p^Ω.card * (1-p)^(S.card-Ω.card) * (1-p)^B.card := by
      refine sum_congr rfl fun Ω hΩ => ?_
      have hm := card_le_card (mem_powerset.mp hΩ)
      rw [show Fintype.card I - Ω.card = S.card - Ω.card + B.card by omega,pow_add,mul_assoc]
    _ = _ := by rw [← sum_mul,hsum,one_mul]

theorem disjoint_bern (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Finset I} (h : Disjoint A B) :
    (bern I hp hp').miss (A ∪ B) = (bern I hp hp').miss A * (bern I hp hp').miss B := by
  rw [miss_bern,miss_bern,miss_bern,card_union_of_disjoint h,pow_add]

theorem negative_bern (hp : 0 ≤ p) (hp' : p ≤ 1) : (bern I hp hp').Negative :=
  fun _ _ h => (disjoint_bern hp hp' h).le

end Law
end Fast.LowerBound
