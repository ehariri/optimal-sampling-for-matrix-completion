import MatrixCompletion.HigherEntryGrid

/-! # From the tall grid to a survival inequality

The alphabet size is chosen once and is finite. It absorbs the constant
coding cost whenever more than the allotted number of blocks are missed.
-/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Leverage

variable {n m r h d w s : ℕ}

private theorem code_bound {a B c u K l M g : ℕ} (bp : 0 < B)
    (large : c*2^K ≤ B) (size : B^K ≤ c*B^a*g)
    (split : l+u = K) (each : M ≤ B^u) (le : M ≤ g) :
    (M:ℝ) ≤ 2^a * (1/2:ℝ)^l * g := by
  have nat : 2^l*M ≤ 2^a*g := by
    by_cases lo : l ≤ a
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lo) le
    have bound : c*2^l ≤ B :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show l ≤ K by omega))).trans large
    have ub : c*B^a*(2^l*M) ≤ c*B^a*g := by
      calc
        _ = c*2^l*B^a*M := by ring
        _ ≤ B * B^a * B^u := Nat.mul_le_mul (Nat.mul_le_mul_right _ bound) each
        _ = B^(1+a+u) := by rw [pow_add,pow_add,pow_one]
        _ ≤ B^K := Nat.pow_le_pow_right bp (by omega)
        _ ≤ _ := size
    have pos : 0 < c*B^a := Nat.pos_of_ne_zero fun he => by
      rw [he,zero_mul] at size
      exact (pow_pos bp _).not_ge size
    exact (Nat.le_of_mul_le_mul_left ub pos).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [div_pow,one_pow,← div_eq_mul_one_div,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact_mod_cast nat

private theorem surv (L : Layout n m r h d w s) (σ : Perm s) (Ω : Sample n m) :
    ∃ l, l + (seen L σ Ω).card = d*h ∧ survival (block L σ) Ω = (1/2:ℝ)^l := by
  let p (i) := Disjoint Ω (block L σ i)
  refine ⟨(univ.filter p).card,?_,?_⟩
  · simpa only [card_univ,Fintype.card_fin] using filter_card_add_filter_neg_card_eq_card p
      (s:=univ)
  · unfold survival
    rw [prod_ite,prod_const,prod_const_one,mul_one]

/-- One common profile forces the survival inequality for every permutation
of the active column labels and for every experiment solving that profile. -/
theorem test (L : Layout n m r h d w s) (hw : 0 < w) :
    ∃ z : Scores n m, Realized r z ∧ ∀ (v : Weight n m) (δ : ℝ), IsLaw v → Solves r δ z v →
      ∀ σ : Perm s, 1-δ ≤ 2^(loss d h) * ∑ Ω, v Ω * survival (block L σ) Ω := by
  let B := (codeCost d h + 1)*2^(d*h)
  have bp : 0 < B := by unfold B; positivity
  have large : codeCost d h * 2^(d*h) ≤ B :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨z,all⟩ := grid L hw bp
  have pos {G : Finset (Mat n m)}
      (sz : B^(d*h) ≤ codeCost d h * B^(loss d h) * G.card) : 0 < G.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at sz
    exact (pow_pos bp _).not_ge sz
  refine ⟨z,?_,?_⟩
  · obtain ⟨G,good,sz,_⟩ := all 1
    obtain ⟨X,hX⟩ := card_pos.mp (pos sz)
    exact ⟨X,good X hX⟩
  intro v δ hv ok σ
  obtain ⟨G,good,sz,each⟩ := all σ
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast pos sz : (0:ℝ) < G.card)).mp
  refine (ok.cut G good).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun Ω _ => ?_
  obtain ⟨l,split,eq⟩ := surv L σ Ω
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (code_bound bp large sz split (each Ω) card_image_le)
    (hv.1 Ω)).trans_eq ?_
  ring

end
end MatrixCompletion.Nonadaptive.Tall
