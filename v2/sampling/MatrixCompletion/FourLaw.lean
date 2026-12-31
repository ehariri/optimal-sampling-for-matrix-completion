import MatrixCompletion.FourLawBase

/-! # Uniform balanced sampling and the projective criterion

We use the cut criterion for unrestricted decoders. A strictly positive
projective bound makes the same uniform distribution on balanced masks
work at every prescribed profile, with a common success probability.
-/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ}

/-- A uniform law on the masks with two positions in each column. -/
def balancedWeight (n : ℕ) : Weight n 2 :=
  fun Ω => if Balanced Ω then
    (((univ.filter (Balanced (n := n))).card : ℝ))⁻¹ else 0

theorem balanced_support {Ω : Sample n 2} (h : balancedWeight n Ω ≠ 0) :
    Balanced Ω := by
  by_contra bad
  exact h (if_neg bad)

theorem balanced_fixed (n : ℕ) : Fixed (balancedWeight n) 4 :=
  fun _ h => balanced_card (balanced_support h)

private theorem balanced_pos (hn : 2 ≤ n) :
    0 < ((univ.filter (Balanced (n := n))).card : ℝ) := by
  obtain ⟨I,_,_,hI⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp)
    (show 2 ≤ (univ : Finset (Fin n)).card by simpa using hn)
  have b : Balanced (I ×ˢ (univ : Finset (Fin 2))) := by
    intro j
    simpa using hI
  exact_mod_cast (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,b⟩⟩ :
    0 < (univ.filter (Balanced (n := n))).card)

theorem balanced_law (hn : 2 ≤ n) : IsLaw (balancedWeight n) := by
  have pos := balanced_pos hn
  refine ⟨fun Ω => ite_nonneg (inv_nonneg.mpr pos.le) le_rfl,?_⟩
  unfold balancedWeight
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ pos.ne'

/-- Necessity allows an arbitrary distribution on balanced masks chosen
separately for each profile. The success guarantee must be common. -/
theorem balanced_necessary {δ : ℝ} {profiles : Scores n 2 → Prop}
    (hu : δ < 1)
    (ok : ∀ z, profiles z → Realized 2 z → ∃ w : Weight n 2, IsLaw w ∧
      (∀ Ω, w Ω ≠ 0 → Balanced Ω) ∧ Solves 2 δ z w) :
    ∃ c : ℝ, 0 < c ∧ ProjBound Balanced profiles c := by
  apply (projective_reduction _ _).mp
  refine ⟨1-δ,sub_pos.mpr hu,?_⟩
  intro z hz F good
  rcases F.eq_empty_or_nonempty with e|⟨X,hX⟩
  · rw [e,card_empty,Nat.cast_zero,mul_zero]
    exact raw_nonneg _ _
  obtain ⟨w,law,supp,solves⟩ := ok z hz ⟨X,good X hX⟩
  refine (solves.cut F good).trans (sum_le_sum fun Ω _ => ?_)
  by_cases hp : w Ω = 0
  · rw [hp,zero_mul]
    exact ite_nonneg (Nat.cast_nonneg _) le_rfl
  rw [if_pos (supp _ hp)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _)
    ((single_le_sum (f:=w) (fun U _ => law.1 U) (mem_univ Ω)).trans law.2.le)

/-- On any set of prescribed profiles, the projective tests are equivalent
to a single uniform balanced law attaining positive uniform success. -/
theorem balanced_iff_profiles (hn : 2 ≤ n) (profiles : Scores n 2 → Prop) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ z, profiles z → Solves 2 δ z (balancedWeight n)) ↔
      ∃ c : ℝ, 0 < c ∧ ProjBound Balanced profiles c := by
  constructor
  · rintro ⟨δ,_,hu,ok⟩
    exact balanced_necessary hu fun z hz _ =>
      ⟨_,balanced_law hn,fun _ => balanced_support,ok z hz⟩
  · intro pr
    obtain ⟨c,hc,h⟩ := (projective_reduction _ _).mpr pr
    let t := ((univ.filter (Balanced (n := n))).card : ℝ)⁻¹
    have tp : 0 < t := inv_pos.mpr (balanced_pos hn)
    let q := min 1 (t*c)
    have qp : 0 < q := lt_min one_pos (mul_pos tp hc)
    have qu : q ≤ 1 := min_le_left _ _
    refine ⟨1-q,sub_nonneg.mpr qu,sub_lt_self _ qp,fun z hz =>
      (solves_iff_cuts (balanced_law hn) (sub_le_self _ qp.le)).mpr ?_⟩
    intro F good
    unfold ObservationCut
    rw [sub_sub_cancel]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg F.card)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h z hz F good) tp.le).trans_eq ?_
    unfold raw
    rw [mul_sum]
    exact sum_congr rfl fun Ω _ => by by_cases b : Balanced Ω <;> simp [b,balancedWeight,t]

theorem balanced_iff_projective (hn : 2 ≤ n) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ z, Solves 2 δ z (balancedWeight n)) ↔
      ∃ c : ℝ, 0 < c ∧ ProjBound (Balanced (n:=n)) (fun _ => True) c := by
  simpa only [true_implies] using balanced_iff_profiles hn (fun _ => True)

/-- The positive projective bound for balanced masks suffices for four
observations in the original fixed-count experiment. -/
theorem balanced_feasible (hn : 2 ≤ n)
    (pr : ∃ c : ℝ, 0 < c ∧ ProjBound (Balanced (n:=n)) (fun _ => True) c) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n 2 2 δ 4 := by
  obtain ⟨δ,hd,hu,ok⟩ := (balanced_iff_projective hn).mpr pr
  refine ⟨δ,hd,hu,4,fun z _ =>
    ⟨_,balanced_law hn,balanced_fixed n,?_,ok z⟩⟩
  rw [fixed_cost (balanced_law hn) (balanced_fixed n)]
  norm_num

end
end MatrixCompletion.Nonadaptive.Four
