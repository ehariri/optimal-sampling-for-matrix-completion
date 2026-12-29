import MatrixCompletion.NABernoulliTime

/-! # From list success on independent draws to independent inclusion -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Sampling
variable {n m : ℕ}

private theorem bor_inclusion (π : Entry n m → ℝ) (nn : ∀ i, 0 ≤ π i)
    (mass : ∑ i, π i = 1) (b : ℝ) (hb : 0 ≤ b) :
    let w := bern (fun e => 1 - Real.exp (-b * π e))
    IsLaw w ∧ Independent w ∧ cost w ≤ b := by
  let p : Entry n m → ℝ := fun e => 1 - Real.exp (-b * π e)
  have lo (e) : 0 ≤ p e := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (nn e)))
  have hi (e) : p e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨bern_law p lo hi, bern_independent p lo hi, ?_⟩
  change cost (bern p) ≤ b
  rw [bern_cost]
  calc
    _ ≤ ∑ e, b * π e := by
      refine sum_le_sum fun e _ => ?_
      unfold p
      linarith only [Real.add_one_le_exp (-b * π e)]
    _ = b := by rw [← mul_sum, mass, mul_one]

/-- The same inclusion law works at every list size and for every
nonnegative reward function on masks. -/
theorem bor_transfer (π : Entry n m → ℝ) (nn : ∀ i, 0 ≤ π i) (mass : ∑ i, π i = 1)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ b ∧
      ∀ (D : ℕ) (a : Sample n m → ℝ), (∀ Ω, 0 ≤ a Ω) →
        Real.exp (-b) * b^D * (∑ Ω : Sample n m, if Ω.card = D then
          (∏ e ∈ Ω, π e) * a Ω else 0) ≤ ∑ Ω, w Ω * a Ω := by
  obtain ⟨law, ind, cheap⟩ := bor_inclusion π nn mass b hb
  refine ⟨_, law, ind, cheap, fun D a ha => ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun Ω _ => ?_
  by_cases size : Ω.card = D
  · rw [if_pos size, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (ha Ω)
    let u := fun e => Real.exp (-b * π e)
    have eq : Real.exp (-b) = (∏ e ∈ Ω, u e) * (∏ e ∈ Ωᶜ, u e) := by
      rw [prod_mul_prod_compl]
      simp only [u, ← Real.exp_sum, ← mul_sum, mass, mul_one]
    have bound (e) : u e * (b * π e) ≤ 1 - u e := by
      have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b * π e))
        (Real.exp_pos (-b * π e)).le
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at aux
      unfold u
      rw [neg_mul]
      linarith only [aux]
    calc
      _ = (∏ e ∈ Ω, u e * (b * π e)) * (∏ e ∈ Ωᶜ, u e) := by
        rw [eq, prod_mul_distrib, prod_mul_distrib, prod_const, size]
        ring
      _ ≤ (∏ e ∈ Ω, (1 - u e)) * (∏ e ∈ Ωᶜ, u e) :=
        mul_le_mul_of_nonneg_right
          (prod_le_prod (fun e _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg hb (nn e)))
            (fun e _ => bound e)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = _ := by simp only [bern, sub_sub_cancel, u]
  · rw [if_neg size, mul_zero]
    exact mul_nonneg (law.1 Ω) (ha Ω)

/-- Keep the single Poisson term for exactly D draws. Repeated draws
are permitted and the reward depends only on the resulting mask. -/
theorem bor_transfer_iid (π : Entry n m → ℝ) (nn : ∀ i, 0 ≤ π i) (mass : ∑ i, π i = 1)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ b ∧
      ∀ (D : ℕ) (a : Sample n m → ℝ), (∀ Ω, 0 ≤ a Ω) →
        Real.exp (-b) * b^D / D.factorial * (∑ x : Fin D → Entry n m,
          (∏ i, π (x i)) * a (univ.image x)) ≤ ∑ Ω, w Ω * a Ω := by
  obtain ⟨law, ind, cheap⟩ := bor_inclusion π nn mass b hb
  let w := bern (fun e => 1 - Real.exp (-b * π e))
  refine ⟨w, law, ind, cheap, fun D a ha => ?_⟩
  let p : Law n m := ⟨π, nn, mass⟩
  have mask (Ω : Sample n m) :
      pois b D * (∑ x : Fin D → Entry n m, if univ.image x = Ω then
        ∏ i, π (x i) else 0) ≤ w Ω := by
    have h := poissonized_iid b p (fun S => S = Ω)
    have e : chance w (fun S => S = Ω) = w Ω := by
      rw [chance, sum_eq_single Ω]
      · exact if_pos rfl
      · exact fun _ _ hne => if_neg hne
      · simp
    rw [← e]
    refine le_trans ?_ (le_hasSum h D (fun k _ => mul_nonneg (pois_nonneg hb k)
      (sum_nonneg fun x _ => by
        split
        · exact prod_nonneg fun i _ => nn (x i)
        · exact le_rfl)))
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (pois_nonneg hb _)
    by_cases hx : univ.image x = Ω <;> simp [hx, p]
  refine le_trans ?_ (sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_right (mask Ω) (ha Ω))
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp [pois, mul_div_assoc]

end
end MatrixCompletion.Nonadaptive
