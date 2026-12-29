import MatrixCompletion.BorList
import MatrixCompletion.BorListKernel

/-! # Rare independent inclusion from lists and a boundary plan -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage
attribute [local instance] rectMatSpace rectMatSingleton

/-- The draw law and all the measurable lists are fixed at the score profile.
Any target on that profile must occur on the list with the stated probability
over D independent draws. The list sees only the mask and observed values. -/
def BorLists (n m r D : ℕ) (R C : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ π : Law n m, ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Real.exp (C*R) ∧
      ∃ L : Sample n m → Fin N → Mat n m → Mat n m, (∀ Ω i, Measurable (L Ω i)) ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          D.factorial / (2*R)^D ≤ ∑ x : Fin D → Entry n m,
            if ∃ i, L (univ.image x) i (sampleProj (univ.image x) X) = X then
              ∏ j, π.prob (x j) else 0

variable {n m r D : ℕ} {R C K q b : ℝ}

/-- For any mean b, the term for D draws alone gives this success guarantee. -/
theorem bor_list_plan (hR : 0 < R) (lists : BorLists n m r D R C)
    (hb : 0 ≤ b) (hq : q ≤ Real.exp (-b-C*R) * (b/(2*R))^D) :
    BorFeasible n m r (1-q) b := by
  intro z hz
  obtain ⟨π,N,hN,cap,L,meas,hit⟩ := lists z hz
  choose A cover using fun Ω => bor_list_rule hN (L Ω) (meas Ω)
  obtain ⟨w, law, ind, cheap, transfer⟩ :=
    bor_transfer_iid π.prob π.nonneg π.mass b hb
  refine ⟨w, law, ind, cheap, bor_mask law A ?_⟩
  intro X S hs
  rw [sub_sub_cancel]
  refine hq.trans (le_trans ?_ (transfer D (fun Ω => (A Ω).success Ω X)
    (fun Ω => (A Ω).nonneg Ω X)))
  have fp : 0 < (D.factorial:ℝ) := by exact_mod_cast D.factorial_pos
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  have guest : 1 / Real.exp (C*R) ≤ 1 / (N:ℝ) := one_div_le_one_div_of_le np cap
  calc
    _ = Real.exp (-b) * b^D / D.factorial *
        (D.factorial / (2*R)^D * (1 / Real.exp (C*R))) := by
      rw [Real.exp_sub,div_pow]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_right (hit X S hs) (by positivity :
        0 ≤ 1 / Real.exp (C*R))).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      have nn : 0 ≤ ∏ j, π.prob (x j) := prod_nonneg fun j _ => π.nonneg _
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_left (guest.trans (cover _ _ X h)) nn
      · rw [zero_mul]
        exact mul_nonneg nn ((A _).nonneg _ _)

private theorem predicted_success (hR : 0 < R) (hD : R/2 ≤ D) (hu : (D:ℝ) ≤ 2*R)
    (hc : 0 ≤ C) (hq : 0 ≤ q)
    (eq : b = Real.exp (2*(C+3)) * R * q^((1:ℝ)/D)) (small : b ≤ R) :
    q ≤ Real.exp (-b-C*R) * (b/(2*R))^D := by
  have dp : (0:ℝ) < D := (half_pos hR).trans_le hD
  have cap : (2:ℝ)^D ≤ Real.exp (-b-C*R) * Real.exp (2*(C+3))^D := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) two D).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [small, hu, mul_le_mul_of_nonneg_right hD
      (by positivity : 0 ≤ C+3)]
  have eq' : b/(2*R) = Real.exp (2*(C+3)) * q^((1:ℝ)/D) / 2 := by
    rw [eq]
    field_simp
  rw [eq', div_pow, mul_pow, ← Real.rpow_mul_natCast hq, div_mul_cancel₀ _ dp.ne',
    Real.rpow_one, ← mul_div_assoc, ← mul_assoc, le_div_iff₀ (by positivity)]
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_right cap hq

/-- Uniform rare-success upper bound. For small predicted budgets use the
measurable lists. Otherwise the plan at success exp(-R) already suffices. -/
theorem bor_list_upper (hR : 0 < R) (hD : R/2 ≤ D) (hu : (D:ℝ) ≤ 2*R)
    (hc : 0 ≤ C) (hk : 1 ≤ K) (lists : BorLists n m r D R C)
    (base : BorFeasible n m r (1 - Real.exp (-R)) (K*R))
    (hq : 0 ≤ q) (he : q ≤ Real.exp (-R)) :
    BorFeasible n m r (1-q) (K * Real.exp (2*(C+3)) * R * q^((1:ℝ)/D)) := by
  let b := Real.exp (2*(C+3)) * R * q^((1:ℝ)/D)
  have hb : 0 ≤ b := by unfold b; positivity
  rw [show K * Real.exp (2*(C+3)) * R * q^((1:ℝ)/D) = K*b by unfold b; ring]
  intro z hz
  rcases le_total b R with small|large
  · obtain ⟨w,law,ind,cost,ok⟩ := bor_list_plan hR lists hb
      (predicted_success hR hD hu hc hq rfl small) z hz
    exact ⟨w,law,ind,cost.trans (le_mul_of_one_le_left hb hk),ok⟩
  obtain ⟨w,law,ind,cost,β,fin,f,p,nn,mass,mask,A,ok⟩ := base z hz
  refine ⟨w,law,ind,cost.trans (mul_le_mul_of_nonneg_left large (zero_le_one.trans hk)),
    β,fin,f,p,nn,mass,mask,A,fun X S hs => ?_⟩
  exact (sub_le_sub_left (sub_le_sub_left he 1) 1).trans (ok X S hs)

end
end MatrixCompletion.Nonadaptive
