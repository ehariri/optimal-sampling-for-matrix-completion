import MatrixCompletion.DeltaClassification

/-! # An exponential obstruction for rank at least two and a fixed observation count -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

private theorem fixed_exp_bound {n m r a b : ℝ} {w H : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b)
    (width : (w:ℝ) ≤ 2*m/r) (many : r ≤ 8*(H:ℝ)) (small : 32*b ≤ n*m) :
    (1 - (max 0 (1 - 2*(8*a/n)/m))^w / 2)^H ≤
      Real.exp (-r/16 * Real.exp (-(64*b/(r*n)))) := by
  let x := 2*(8*a/n)/m
  have x0 : 0 ≤ x := by unfold x; positivity
  have xh : x ≤ 1/2 := by
    unfold x
    rw [div_le_iff₀ hm, ← mul_div_assoc, div_le_iff₀ hn]
    linarith only [small,hab]
  have pos : 0 < 1-x := by linarith only [xh]
  have lg : -(2*x) ≤ Real.log (1-x) := by
    have inv : (1-x)⁻¹ ≤ 1+2*x := (inv_le_iff_one_le_mul₀ pos).mpr
      (by nlinarith only [mul_nonneg x0 (show 0 ≤ 1-2*x by linarith only [xh])])
    linarith only [inv,Real.one_sub_inv_le_log_of_pos pos]
  have lim : (w:ℝ)*(2*x) ≤ 64*b/(r*n) := by
    calc
      _ ≤ (2*m/r)*(2*x) := mul_le_mul_of_nonneg_right width (by positivity)
      _ = 64*a/(r*n) := by unfold x; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hab]) (by positivity)
  let p := (max 0 (1-x))^w
  have miss : Real.exp (-(64*b/(r*n))) ≤ p := by
    unfold p
    rw [max_eq_right pos.le, ← Real.exp_log (pow_pos pos w), Real.log_pow, Real.exp_le_exp]
    linarith only [lim,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) w)]
  have hp := (Real.exp_pos _).le.trans miss
  have hp' : p ≤ 1 := pow_le_one₀ (by positivity)
    (max_le zero_le_one (sub_le_self _ x0))
  calc
    (1-p/2)^H ≤ Real.exp (-(p/2))^H := pow_le_pow_left₀ (by linarith only [hp'])
      (by linarith only [Real.add_one_le_exp (-(p/2))]) H
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right many hp, mul_le_mul_of_nonneg_left miss hr.le]

/-- On the flat score profile, a fixed count forces the average success over
hidden column permutations to decay with the number of unresolved signs. -/
theorem fixed_exp_all {n m r : ℕ} {δ b : ℝ} {d : Model}
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : d = .fixed ∨ d = .successive ∨ d = .deterministic)
    (h : Feasible d n m r δ b) (small : 32*b ≤ (n:ℝ)*m) :
    1-δ ≤ Real.exp (-(r:ℝ)/16 * Real.exp (-(64*b/((r:ℝ)*n)))) := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  obtain ⟨G⟩ := geometry rp hrm hmn
  obtain ⟨j, plan⟩ := h
  obtain ⟨w, law, allowed, bound, ok⟩ :=
    plan _ (flat_realized np mp (G.family (Equiv.refl _)))
  obtain ⟨k,fixed⟩ : ∃ k, Fixed w k := by
    rcases hd with rfl | rfl | rfl
    · exact ⟨j,allowed⟩
    · exact ⟨j,Successive.fixed allowed⟩
    · obtain ⟨T,rfl⟩ := (show ∃ T, w = point T from allowed)
      exact ⟨T.card, point_allowed .fixed np mp T⟩
  rw [fixed_cost law fixed] at bound
  obtain ⟨F,good⟩ := ok.geometry_payoff rp hrm hmn
  have width : (⌈(m:ℝ)/r⌉₊:ℝ) ≤ 2*m/r := by
    rw [mul_div_assoc]
    have one : 1 ≤ (m:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)]
  let C := Real.exp (-(r:ℝ)/16 * Real.exp (-(64*b/((r:ℝ)*n))))
  calc
    1-δ ≤ ∑ Ω, w Ω * ((∑ σ : Equiv.Perm (Fin m), payoff (rectangles F σ) Ω) /
        Fintype.card (Equiv.Perm (Fin m))) := by
      simp_rw [← mul_div_assoc, mul_sum]
      rw [← sum_div,sum_comm,le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by simp [mul_comm]; ring)) (sum_le_sum (s:=univ) fun σ _ => good σ)
    _ ≤ ∑ Ω, w Ω * C := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases e : w Ω = 0
      · simp [e]
      have cap : (Ω.card:ℝ) ≤ b := by rw [fixed Ω e]; exact bound
      obtain ⟨H,_,many,perm⟩ := perm_survival hr hrm hmn F Ω
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (perm.trans ?_)) (law.1 Ω)
      · exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => payoff_le_survival _ _) (by positivity)
      · exact fixed_exp_bound (by positivity) (by positivity) (by positivity)
          (by positivity) cap width (by exact_mod_cast many) small
    _ = C := by rw [← sum_mul, law.2, one_mul]

end MatrixCompletion.Nonadaptive
