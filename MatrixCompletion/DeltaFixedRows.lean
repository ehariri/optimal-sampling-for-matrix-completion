import MatrixCompletion.DeltaBound
import MatrixCompletion.DeltaRisk
import MatrixCompletion.NARows

/-! # A fixed-count obstruction from independent row signs at every rank -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

/-- With disjoint sign supports, each observation can reveal at most one sign. -/
theorem survival_count {n m K : ℕ} (B : Fin K → Sample n m)
    (ds : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (Ω : Sample n m) :
    survival B Ω ≤ (2:ℝ)^Ω.card / 2^K := by
  let J := univ.filter (fun i => Disjoint Ω (B i))
  let T := univ.filter (fun i => ¬ Disjoint Ω (B i))
  have hits : T.card ≤ Ω.card := by
    let C (i : Fin K) := Ω ∩ B i
    have diff : T.toSet.PairwiseDisjoint C := by
      intro i _ j _ ne
      exact (ds i j ne).mono inter_subset_right inter_subset_right
    calc
      _ = ∑ _ ∈ T, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ T, (C i).card := by
        refine sum_le_sum fun i hi => card_pos.mpr ?_
        obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
        exact ⟨x,mem_inter.mpr ⟨hx,hb⟩⟩
      _ = (T.biUnion C).card := (card_biUnion diff).symm
      _ ≤ Ω.card := card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_left))
  have split : J.card + T.card = K := by
    simpa only [card_univ,Fintype.card_fin] using
      (filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => Disjoint Ω (B i)))
  have formula : survival B Ω = (1/2:ℝ)^J.card := by
    rw [survival,← prod_filter]
    simp [J]
  rw [formula, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Every fixed, successive, or deterministic design must resolve enough
of the `n` row signs on a flat profile, at any positive rank. -/
theorem fixed_rows_all {n m r : ℕ} {δ b : ℝ} {d : Model}
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : d = .fixed ∨ d = .successive ∨ d = .deterministic)
    (h : Feasible d n m r δ b) :
    ∃ k : ℕ, (k:ℝ) ≤ b ∧ 1-δ ≤ (2:ℝ)^k / (2:ℝ)^n := by
  obtain ⟨F,⟨e,_⟩,good⟩ := row_family hr (hrm.trans hmn) hrm
  have count : F.k = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hz (a) : ∃ S : CompactSVD (F.matrix a) r, scores S = flat n m r := by
    obtain ⟨S,eq,_⟩ := good a
    exact ⟨S,eq⟩
  obtain ⟨a⟩ := F.inhabited
  obtain ⟨j,plan⟩ := h
  obtain ⟨w,law,allowed,bound,ok⟩ := plan (flat n m r) ⟨F.matrix a,hz a⟩
  obtain ⟨k,fixed⟩ : ∃ k, Fixed w k := by
    rcases hd with rfl | rfl | rfl
    · exact ⟨j,allowed⟩
    · exact ⟨j,Successive.fixed allowed⟩
    · obtain ⟨T,rfl⟩ := (show ∃ T, w = point T from allowed)
      exact ⟨T.card, point_allowed .fixed (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm) T⟩
  rw [fixed_cost law fixed] at bound
  refine ⟨k,bound,(ok.payoff_bound hr F hz).trans ?_⟩
  calc
    _ ≤ ∑ Ω, w Ω * ((2:ℝ)^k / 2^n) := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases he : w Ω = 0
      · simp [he]
      refine mul_le_mul_of_nonneg_left ((payoff_le_survival _ _).trans ?_) (law.1 Ω)
      exact (survival_count F.cells F.disj Ω).trans_eq (by rw [fixed Ω he, count])
    _ = _ := by rw [← sum_mul, law.2, one_mul]

end MatrixCompletion.Nonadaptive
