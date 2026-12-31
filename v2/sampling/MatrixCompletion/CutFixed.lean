import MatrixCompletion.CutCompact
import MatrixCompletion.CutLower

/-! # Positive success under a fixed observation count -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

variable {n m r k : ℕ} {δ c : ℝ}

open private projection_card_mono from MatrixCompletion.CutLower in
/-- Every supported mask can be padded to size k without identifying
any pair of observations that was previously distinct. -/
theorem projection_of_fixed (hk : k ≤ n*m)
    (ok : Feasible .fixed n m r δ (k:ℝ)) :
    ProjectionBound n m r k (1-δ) := by
  intro z G good
  let f (Ω : Sample n m) : ℝ := (G.image (sampleProj Ω)).card
  let s (Ω : Sample n m) := if Ω.card = k then f Ω else 0
  let C := ∑ Ω, s Ω
  have snn (Ω) : 0 ≤ s Ω := ite_nonneg (Nat.cast_nonneg _) le_rfl
  change (1-δ) * G.card ≤ C
  rcases G.eq_empty_or_nonempty with empty|⟨X,hX⟩
  · rw [empty,card_empty,Nat.cast_zero,mul_zero]
    exact sum_nonneg fun Ω _ => snn Ω
  obtain ⟨j,plan⟩ := ok
  obtain ⟨w,hw,allow,bound,solves⟩ := plan z ⟨X,good X hX⟩
  change Fixed w j at allow
  rw [fixed_cost hw allow] at bound
  have room : k ≤ (univ : Sample n m).card := by simpa [Entry] using hk
  refine (solves.cut G good).trans ?_
  calc
    _ ≤ ∑ Ω, w Ω * C := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases h : w Ω = 0
      · simp [h]
      have size : Ω.card ≤ k := (allow Ω h).trans_le (Nat.cast_le.mp bound)
      obtain ⟨T,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ Ω) size room
      refine mul_le_mul_of_nonneg_left ?_ (hw.1 Ω)
      calc
        f Ω ≤ f T := Nat.cast_le.mpr (projection_card_mono G sub)
        _ = s T := (if_pos sz).symm
        _ ≤ C := single_le_sum (f:=s) (fun U _ => snn U) (mem_univ T)
    _ = C := by rw [← sum_mul,hw.2,one_mul]

/-- The uniform law on k-masks works simultaneously at every score profile.
The decoder may still depend on the profile. -/
theorem fixed_of_projection (hk : k ≤ n*m) (hc : 0 < c)
    (h : ProjectionBound n m r k c) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∃ w : Weight n m, IsLaw w ∧ Fixed w k ∧
      ∀ z, Solves r δ z w := by
  let T := univ.filter fun Ω : Sample n m => Ω.card = k
  have room : k ≤ (univ : Sample n m).card := by simpa [Entry] using hk
  obtain ⟨Ω,_,_,sz⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) room
  have pos : 0 < (T.card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨Ω,mem_filter.mpr ⟨mem_univ _,sz⟩⟩ : 0 < T.card)
  let t := (T.card:ℝ)⁻¹
  have tp : 0 < t := inv_pos.mpr pos
  let w : Weight n m := fun Ω => if Ω.card = k then t else 0
  have law : IsLaw w := by
    refine ⟨fun Ω => ite_nonneg tp.le le_rfl,?_⟩
    unfold w
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  have fixed : Fixed w k := by
    intro Ω hΩ
    by_contra ne
    exact hΩ (if_neg ne)
  let q := min 1 (t*c)
  have qp : 0 < q := lt_min one_pos (mul_pos tp hc)
  have qu : q ≤ 1 := min_le_left _ _
  have du := sub_le_self (1:ℝ) qp.le
  refine ⟨1-q,sub_nonneg.mpr qu,sub_lt_self _ qp,w,law,fixed,fun z =>
    (solves_iff_cuts law du).mpr ?_⟩
  intro G good
  unfold ObservationCut
  rw [sub_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg G.card)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h z G good) tp.le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun U _ => by by_cases he : U.card = k <;> simp [he,w]

/-- A fixed budget permits some positive uniform success if and only if
the sum of the projection ratios at that mask size is bounded away from zero. -/
theorem fixed_positive_iff (hk : k ≤ n*m) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n m r δ (k:ℝ)) ↔
      ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r k c := by
  constructor
  · rintro ⟨δ,_,hu,ok⟩
    exact ⟨1-δ,sub_pos.mpr hu,projection_of_fixed hk ok⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨δ,hd,hu,w,law,fixed,ok⟩ := fixed_of_projection hk hc h
    exact ⟨δ,hd,hu,k,fun z _ => ⟨w,law,fixed,(fixed_cost law fixed).le,ok z⟩⟩

end MatrixCompletion.Nonadaptive
