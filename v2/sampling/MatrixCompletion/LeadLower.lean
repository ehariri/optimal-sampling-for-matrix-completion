import MatrixCompletion.LeadBase

/-! # From a leading test to feasible inclusions

Reserve a fixed positive share t of the budget for uniform exploration.
Once b is small, lower-degree masks suffice on every excluded subfamily.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage
variable {n m r d : ℕ} {b t ε h : ℝ}

private theorem lead_floor (hb : 0 < b) (hu : b ≤ 1)
    (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (cost : ∑ e, p e ≤ b)
    (A : Sample n m) :
    (1-b)^(n*m) * (∏ e ∈ A, p e) ≤ bern p A := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ => hp e)
  calc
    _ ≤ (1-b)^Aᶜ.card := pow_le_pow_of_le_one (sub_nonneg.mpr hu) (sub_le_self _ hb.le)
      (by simpa [Entry] using card_le_univ Aᶜ)
    _ = ∏ _ ∈ Aᶜ, (1-b) := by rw [prod_const]
    _ ≤ _ := prod_le_prod (fun _ _ => sub_nonneg.mpr hu) fun e _ =>
      sub_le_sub_left ((single_le_sum (f:=p) (fun i _ => hp i) (mem_univ e)).trans cost) _

private theorem lead_main (hb : 0 < b) (hu : b ≤ 1) (tu : t ≤ 1)
    (p x : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (up : ∀ e, p e ≤ 1)
    (cost : ∑ e, p e ≤ b) (hx : ∀ e, 0 ≤ x e) (lo : ∀ e, b*(1-t)*x e ≤ p e)
    (G : Finset (Mat n m)) (good : h*G.card ≤ leadTerm d x G) :
    ObservationCut (bern p) (b^d * ((1-b)^(n*m) * (1-t)^d * h)) G := by
  have tn := sub_nonneg.mpr tu
  have bn := sub_nonneg.mpr hu
  unfold ObservationCut
  rw [show b^d * ((1-b)^(n*m) * (1-t)^d * h) * G.card =
    ((1-b)^(n*m) * (b*(1-t))^d) * (h*G.card) by rw [mul_pow]; ring]
  refine (mul_le_mul_of_nonneg_left good (by positivity)).trans ?_
  unfold leadTerm
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  split
  next eq =>
    rw [← mul_assoc,mul_assoc _ _ (∏ e ∈ A, x e)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (lead_floor hb hu p hp cost A))
      (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← eq,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun e _ => mul_nonneg (by positivity) (hx e)) fun e _ => lo e
  next =>
    rw [mul_zero]
    exact mul_nonneg ((bern_law p hp up).1 A) (Nat.cast_nonneg _)

private theorem lead_short {s : ℝ} (hb : 0 < b) (hu : b ≤ 1) (ht : 0 ≤ t) (tu : t ≤ 1)
    (hs : 0 ≤ s) (su : s ≤ 1) (hh : 0 ≤ h) (tiny : b*h ≤ s^d * ε)
    (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e) (up : ∀ e, p e ≤ 1)
    (cost : ∑ e, p e ≤ b) (floor : ∀ e, b*s ≤ p e)
    (G : Finset (Mat n m)) (large : ε*G.card ≤ leadLow d G) :
    ObservationCut (bern p) (b^d * ((1-b)^(n*m) * (1-t)^d * h)) G := by
  have bn := sub_nonneg.mpr hu
  have eff : (1-t)^d ≤ 1 := pow_le_one₀ (sub_nonneg.mpr tu) (sub_le_self _ ht)
  have scale : (1-t)^d * (b*h) ≤ s^d * ε :=
    (mul_le_of_le_one_left (mul_nonneg hb.le hh) eff).trans tiny
  unfold ObservationCut
  apply le_of_mul_le_mul_left _ hb
  calc
    _ = (1-b)^(n*m) * b^d * ((1-t)^d * (b*h)) * G.card := by ring
    _ ≤ (1-b)^(n*m) * b^d * (s^d * ε) * G.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by positivity))
        (Nat.cast_nonneg _)
    _ = ((1-b)^(n*m) * (b*s)^d) * (ε*G.card) := by rw [mul_pow]; ring
    _ ≤ ((1-b)^(n*m) * (b*s)^d) * leadLow d G :=
      mul_le_mul_of_nonneg_left large (by positivity)
    _ ≤ _ := by
      unfold leadLow
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun A _ => ?_
      split
      next lt =>
        rw [← mul_assoc b (bern p A)]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc
          _ ≤ (1-b)^(n*m) * ((b*s)^A.card * (b*s)) := by
            rw [← pow_succ]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
              (mul_le_one₀ hu hs su) lt) (by positivity)
          _ ≤ (1-b)^(n*m) * ((∏ e ∈ A, p e) * b) := by
            rw [← prod_const]
            exact mul_le_mul_of_nonneg_left (mul_le_mul
              (prod_le_prod (fun _ _ => by positivity) fun e _ => floor e)
              (mul_le_of_le_one_right hb.le su) (by positivity) (prod_nonneg fun e _ => hp e))
              (by positivity)
          _ ≤ _ := by
            rw [← mul_assoc,mul_comm b]
            exact mul_le_mul_of_nonneg_right (lead_floor hb hu p hp cost A) hb.le
      next =>
        rw [mul_zero]
        exact mul_nonneg hb.le (mul_nonneg ((bern_law p hp up).1 A) (Nat.cast_nonneg _))

/-- A passing level h yields a success of order h times b^d. -/
theorem lead_lower (hn : 0 < n) (hm : 0 < m) (hb : 0 < b) (hu : b ≤ 1)
    (ht : 0 ≤ t) (tu : t ≤ 1) (hh : 0 ≤ h) (test : LeadTest n m r d ε h)
    (tiny : b*h ≤ (t/((n:ℝ)*m))^d * ε) :
    Feasible .bernoulli n m r (1 - b^d * ((1-b)^(n*m) * (1-t)^d * h)) b := by
  let s := t/((n:ℝ)*m)
  have hs : 0 ≤ s := by unfold s; positivity
  have su : s ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)*m)).mpr
    (tu.trans (by exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos hn hm)))
  have tn := sub_nonneg.mpr tu
  have bn := sub_nonneg.mpr hu
  refine (bern_iff_cuts (sub_le_self _ (by positivity))).mpr ?_
  intro z hz F hF
  obtain ⟨x,hx,total,hit⟩ := test z hz F hF
  let p : Entry n m → ℝ := fun e => b * ((1-t)*x e + s)
  have hp (e) : 0 ≤ p e := mul_nonneg hb.le (add_nonneg (mul_nonneg tn (hx e)) hs)
  have cost : ∑ e, p e ≤ b := by
    unfold p
    rw [← mul_sum,sum_add_distrib,← mul_sum,total,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    unfold s
    rw [mul_div_cancel₀ _ (by positivity),mul_one,sub_add_cancel,mul_one]
  have up (e) : p e ≤ 1 :=
    ((single_le_sum (f:=p) (fun i _ => hp i) (mem_univ e)).trans cost).trans hu
  refine ⟨p,hp,up,cost,fun G sub => ?_⟩
  rw [sub_sub_cancel]
  rcases le_total (leadLow d G) (ε * G.card) with low | high
  · refine lead_main hb hu tu p x hp up cost hx ?_ G (hit G sub low)
    intro e
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) hb.le
  · exact lead_short hb hu ht tu hs su hh tiny p hp up cost
      (fun e => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg tn (hx e))) hb.le)
      G high

end MatrixCompletion.Nonadaptive
