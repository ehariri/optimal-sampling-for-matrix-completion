import MatrixCompletion.DeltaPerm
import MatrixCompletion.DeltaTail

/-! # A linear success bound for a fixed observation pattern -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax
variable {n m r k : ℕ}

theorem survival_le_one (B : Fin k → Sample n m) (Ω : Sample n m) :
    survival B Ω ≤ 1 :=
  prod_le_one (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)

theorem survival_nonneg (B : Fin k → Sample n m) (Ω : Sample n m) :
    0 ≤ survival B Ω := prod_nonneg fun _ _ => by split <;> norm_num

/-- Each hit requires a different observed entry. -/
theorem survival_few (B : Fin k → Sample n m) (Ω : Sample n m)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (many : n ≤ 4*k) (tiny : 8*Ω.card < n) :
    survival B Ω * ((n:ℝ)*n) ≤ 2^12 := by
  let J := univ.filter (fun i => Disjoint Ω (B i))
  let T := univ.filter (fun i => ¬ Disjoint Ω (B i))
  have hits : T.card ≤ Ω.card := by
    let C (i : Fin k) := Ω ∩ B i
    have diff : T.toSet.PairwiseDisjoint C := by
      intro i _ j _ ne
      exact (disj i j ne).mono inter_subset_right inter_subset_right
    calc
      _ = ∑ _ ∈ T, (1:ℕ) := by simp
      _ ≤ ∑ i ∈ T, (C i).card := by
        refine sum_le_sum fun i hi => card_pos.mpr ?_
        obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
        exact ⟨x,mem_inter.mpr ⟨hx,hb⟩⟩
      _ = (T.biUnion C).card := (card_biUnion diff).symm
      _ ≤ Ω.card := card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_left))
  have split : J.card + T.card = k := by
    simpa only [card_univ,Fintype.card_fin] using
      (filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => Disjoint Ω (B i)))
  have count : (n:ℝ) ≤ 8*J.card := by exact_mod_cast (show n ≤ 8*J.card by omega)
  have formula : survival B Ω = (1/2:ℝ)^J.card := by
    rw [survival,← prod_filter]
    simp [J]
  have grow (t : ℕ) : (t:ℝ)*t ≤ 4*(2:ℝ)^t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ,Nat.cast_succ]
      by_cases ht : 3 ≤ t
      · have g : (3:ℝ) ≤ t := by exact_mod_cast ht
        nlinarith only [ih,show 0 ≤ ((t:ℝ)-3) * (t+1) by exact mul_nonneg (by linarith) (by positivity)]
      interval_cases t <;> norm_num
  rw [formula,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) count, grow J.card,
    show 0 ≤ (2:ℝ)^J.card by positivity]

theorem rectangles_disj (F : Geometry n m r) (σ : Equiv.Perm (Fin m))
    (i j : Fin F.k) (ne : i ≠ j) : Disjoint (rectangles F σ i) (rectangles F σ j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  exact disjoint_left.mp (F.disj i j ne) (mem_product.mp hi).1 (mem_product.mp hj).1

theorem payoff_le_survival (B : Fin k → Sample n m) (Ω : Sample n m) :
    payoff B Ω ≤ survival B Ω := by
  unfold payoff
  split
  · exact survival_nonneg _ _
  · exact le_rfl

private theorem mean_le_of_all {ι : Type} [Fintype ι] [Nonempty ι] {x y : ℝ}
    (g : ι → ℝ) (h : ∀ i, g i * x ≤ y) :
    ((∑ i, g i) / Fintype.card ι) * x ≤ y := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),sum_mul]
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp [mul_comm])

/-- For every mask, the average over hidden permutations charges at most
a constant times its size divided by the constant-error joint rate. -/
theorem payoff_cost (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (F : Geometry n m r) (Ω : Sample n m) :
    ((∑ σ : Equiv.Perm (Fin m), payoff (rectangles F σ) Ω) /
      Fintype.card (Equiv.Perm (Fin m))) * jointRate n m r (1/10) ≤ 2^50 * Ω.card := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have pos : 0 ≤ jointRate n m r (1/10) := zero_le_one.trans
    (jointRate_one rp hrm hmn (by norm_num) le_rfl)
  by_cases e : Ω = ∅
  · simp [e,payoff]
  by_cases small : (Ω.card : ℝ) ≤ jointRate n m r (1/10) / 2^10
  case neg =>
    refine mean_le_of_all _ fun σ => ?_
    have ub := (payoff_le_survival (rectangles F σ) Ω).trans (survival_le_one _ _)
    refine (mul_le_of_le_one_left pos ub).trans ?_
    linarith only [small,Nat.cast_nonneg (α:=ℝ) Ω.card]
  by_cases big : n ≤ 8*Ω.card
  case neg =>
    refine mean_le_of_all _ fun σ => ?_
    have bound := survival_few (rectangles F σ) Ω (rectangles_disj F σ) F.many (by omega)
    have top : jointRate n m r (1/10) ≤ (n:ℝ)*n := by
      refine (min_le_left _ _).trans ?_
      exact_mod_cast Nat.mul_le_mul_left n hmn
    have one : (1:ℝ) ≤ Ω.card := by
      exact_mod_cast (show 1 ≤ Ω.card from card_pos.mpr (nonempty_iff_ne_empty.mpr e))
    rw [payoff,if_neg e]
    refine (mul_le_mul_of_nonneg_left top (survival_nonneg _ _)).trans (bound.trans ?_)
    linarith only [one]
  obtain ⟨H,_,many,perm⟩ := perm_survival hr hrm hmn F Ω
  have width : (⌈(m:ℝ)/r⌉₊:ℝ) ≤ 2*m/r := by
    rw [mul_div_assoc]
    have one : 1 ≤ (m:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)]
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ perm) pos).trans ?_
  · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => payoff_le_survival _ _) (by positivity)
  · unfold jointRate at small ⊢
    rw [Nat.cast_mul,Nat.cast_mul] at small ⊢
    exact delta_tail (H:=H) (by positivity) (by positivity) (by exact_mod_cast hr)
      (by positivity) (by exact_mod_cast big) width (by exact_mod_cast many) small

/-- Turn a per-pattern bound into an expected budget bound. -/
theorem average_payoff {ι : Type} [Fintype ι] [Nonempty ι]
    (g : ι → Sample n m → ℝ) {x q C : ℝ} {w : Weight n m}
    (hw : IsLaw w) (hx : 0 ≤ x)
    (good : ∀ i, q ≤ ∑ Ω, w Ω * g i Ω)
    (bound : ∀ Ω, ((∑ i, g i Ω) / Fintype.card ι) * x ≤ C * Ω.card) :
    q * x ≤ C * cost w := by
  have pos : (0:ℝ) < Fintype.card ι := by positivity
  have avg : q ≤ ∑ Ω, w Ω * ((∑ i, g i Ω) / Fintype.card ι) := by
    simp_rw [← mul_div_assoc, mul_sum]
    rw [← sum_div,sum_comm,le_div_iff₀ pos]
    exact le_trans (le_of_eq (by simp [mul_comm])) (sum_le_sum (s:=univ) fun i _ => good i)
  refine (mul_le_mul_of_nonneg_right avg hx).trans ?_
  rw [sum_mul,cost,mul_sum]
  refine sum_le_sum fun Ω _ => ?_
  rw [mul_assoc,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (bound Ω) (hw.1 Ω)

end
end MatrixCompletion.Nonadaptive
