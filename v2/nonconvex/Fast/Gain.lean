import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Absorbing derivative costs in the matching count

For degree d and moment order 2k, the matching has Q edges and pays
a factor max(1,Q) to the power ⌈Q/10⌉. Split the exponent into two
shares of Q/20. The first covers the high arities H in both forests
and trees. A tree may spend the second on the extra k^(1/40) after
taking the moment root. At k = 1 the root factor costs nothing.

All powers involving fractional exponents are real powers. The gains
below are deterministic and require only the two cardinality estimates
on the matching. In particular they also apply at Q = 0.
-/

open Finset
noncomputable section
namespace Fast.Gain

/-- This is the integer factor supplied by the matching count. -/
def gain (Q : ℕ) : ℕ := (max 1 Q)^((Q+9)/10)

def base (H : ℕ) : ℝ := (max 1 H : ℕ)

def branch (H : ℕ) : ℝ := base H ^ ((H : ℝ) / 80)

def root (t : ℕ) : ℝ := (t : ℝ) ^ (1/40 : ℝ)

def share (Q : ℕ) : ℝ := base Q ^ ((Q : ℝ) / 20)

variable {Q k d H t : ℕ}

theorem base_ge (H : ℕ) : 1 ≤ base H := by
  unfold base
  exact_mod_cast (le_max_left 1 H)

theorem base_pos (H : ℕ) : 0 < base H := lt_of_lt_of_le zero_lt_one (base_ge H)

theorem share_ge (Q : ℕ) : 1 ≤ share Q :=
  Real.one_le_rpow (base_ge Q) (by positivity)

theorem gain_pos (Q : ℕ) : 0 < (gain Q : ℝ) := by
  unfold gain
  rw [Nat.cast_pow]
  exact pow_pos (base_pos Q) _

/-- Both shares together cost at most the integer matching gain. -/
theorem shares_le (Q : ℕ) : share Q * share Q ≤ (gain Q : ℝ) := by
  unfold share gain
  rw [← Real.rpow_add (base_pos Q), Nat.cast_pow]
  change _ ≤ base Q ^ ((Q + 9) / 10 : ℕ)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (base_ge Q)
  have hq : Q ≤ 10 * ((Q+9)/10) := by omega
  have hq' : (Q : ℝ) ≤ 10 * (((Q+9)/10 : ℕ) : ℝ) := by exact_mod_cast hq
  linarith only [hq']

/-- If there are at least kH/2 edges then each high arity can
be compared to twice the matching base. -/
theorem base_le (hk : 0 < k) (hmatch : k*H ≤ 2*Q) : base H ≤ 2 * base Q := by
  have hh : H ≤ k*H := Nat.le_mul_of_pos_left H hk
  have hb : max 1 H ≤ 2 * max 1 Q := by omega
  unfold base
  exact_mod_cast hb

/-- The first half of the exponent supplies the branch saving.
The replacement of the base by twice the matching base costs at most
two per vertex and copy of the expression. -/
theorem branch_share (hk : 0 < k) (hd : H ≤ d) (hmatch : k*H ≤ 2*Q) :
    branch H ^ (2*k) ≤ (2:ℝ)^(2*k*d) * share Q := by
  let a := (H : ℝ) / 80 * ((2*k : ℕ) : ℝ)
  have hz : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ (Q : ℝ)/20 := by
    have h : (k : ℝ) * H ≤ 2 * (Q : ℝ) := by exact_mod_cast hmatch
    unfold a
    push_cast
    linarith only [h]
  have hb : a ≤ ((2*k*d : ℕ) : ℝ) := by
    have h := Nat.mul_le_mul_left (2*k) hd
    have h' : (((2*k : ℕ) : ℝ) * H) ≤ ((2*k*d : ℕ) : ℝ) := by exact_mod_cast h
    unfold a
    linarith only [h', Nat.cast_nonneg (α := ℝ) (2*k*d)]
  rw [branch, ← Real.rpow_mul_natCast (base_pos H).le]
  calc
    _ ≤ (2 * base Q) ^ a :=
      Real.rpow_le_rpow (base_pos H).le (base_le hk hmatch) hz
    _ = (2:ℝ)^a * base Q ^ a := Real.mul_rpow (by norm_num) (base_pos Q).le
    _ ≤ (2:ℝ)^(2*k*d) * share Q := by
      have h₁ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hb
      rw [Real.rpow_natCast] at h₁
      exact mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_le (base_ge Q) ha)
        (Real.rpow_nonneg (base_pos Q).le _) (by positivity)

/-- A forest takes t = 1. For a tree take t = k, including k = 1
when there may be no usable root edges. -/
theorem root_share (ht : t = 1 ∨ (t = k ∧ k ≤ Q)) :
    root t ^ (2*k) ≤ share Q := by
  rcases ht with rfl | ⟨rfl, h⟩
  · simpa [root] using share_ge Q
  · have hbase : (t : ℝ) ≤ base Q := by
      unfold base
      exact_mod_cast h.trans (le_max_right 1 Q)
    rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg t)]
    apply (Real.rpow_le_rpow (Nat.cast_nonneg t) hbase (by positivity)).trans
    apply Real.rpow_le_rpow_of_exponent_le (base_ge Q)
    have h' : (t : ℝ) ≤ Q := by exact_mod_cast h
    push_cast
    linarith only [h']

/-- Scalar matching estimate before the moment root, with the branch
weight retained explicitly. -/
theorem split_gain (hk : 0 < k) (hd : H ≤ d) (hmatch : k*H ≤ 2*Q)
    (ht : t = 1 ∨ (t = k ∧ k ≤ Q)) :
    (branch H * root t)^(2*k) ≤ (2:ℝ)^(2*k*d) * (gain Q : ℝ) := by
  rw [mul_pow]
  have h₁ := branch_share hk hd hmatch
  have h₂ := root_share ht
  have hs : 0 ≤ share Q := zero_le_one.trans (share_ge Q)
  have ht₀ : 0 ≤ root t := by unfold root; positivity
  apply (mul_le_mul h₁ h₂ (pow_nonneg ht₀ _) (mul_nonneg (by positivity) hs)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (shares_le Q) (by positivity)

section Weights

variable {I : Type*} [Fintype I] {α : ℝ}

/-- Only nodes with at least four children contribute to the total H. -/
def heavy (q : I → ℕ) : ℕ := ∑ i, if 4 ≤ q i then q i else 0

/-- Product of the Gevrey costs at the individual vertices. -/
def weight (q : I → ℕ) (α : ℝ) : ℝ := ∏ i, ((q i).factorial : ℝ)^α

theorem heavy_le (q : I → ℕ) : heavy q ≤ ∑ i, q i := by
  apply sum_le_sum
  intro i _
  split <;> omega

theorem heavy_eq_filter (q : I → ℕ) :
    heavy q = ∑ i ∈ univ.filter (fun i => 4 ≤ q i), q i := by
  rw [heavy, sum_filter]

/-- Every high arity is included in H. Small arities cost at most 3!. -/
theorem factorial_product (q : I → ℕ) :
    ∏ i, (q i).factorial ≤ 6 ^ Fintype.card I * (max 1 (heavy q))^(heavy q) := by
  let h := fun i => if 4 ≤ q i then q i else 0
  have hlocal (i : I) : (q i).factorial ≤ 6 * (max 1 (heavy q))^(h i) := by
    by_cases hi : 4 ≤ q i
    · have hle : q i ≤ heavy q := by
        rw [heavy_eq_filter]
        exact single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨mem_univ i, hi⟩)
      rw [show h i = q i from if_pos hi]
      exact (Nat.factorial_le_pow _).trans
        ((Nat.pow_le_pow_left (hle.trans (le_max_right _ _)) _).trans
          (Nat.le_mul_of_pos_left _ (by decide)))
    · have hsmall : q i ≤ 3 := by omega
      rw [show h i = 0 from if_neg hi, pow_zero, mul_one]
      exact (Nat.factorial_le hsmall).trans (by decide)
  calc
    _ ≤ ∏ i, 6 * (max 1 (heavy q))^(h i) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hlocal i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]; rfl

private theorem small_cost (ha : α ≤ 1/80) : (6:ℝ)^α ≤ 2 := by
  have h : α ≤ ((3 : ℕ) : ℝ)⁻¹ := by norm_num; linarith only [ha]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 6) h).trans
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 2)
    (by decide : (3 : ℕ) ≠ 0)).mp
  rw [Real.rpow_inv_natCast_pow (by norm_num) (by decide)]
  norm_num

theorem weight_nonneg (q : I → ℕ) (α : ℝ) : 0 ≤ weight q α :=
  prod_nonneg fun _ _ => by positivity

/-- For every 0 ≤ α ≤ 1/80 the full derivative cost fits inside
the branch factor up to two per vertex. -/
theorem weight_le (q : I → ℕ) (ha : 0 ≤ α) (ha' : α ≤ 1/80) :
    weight q α ≤ (2:ℝ) ^ Fintype.card I * branch (heavy q) := by
  have h : (∏ i, ((q i).factorial : ℝ)) ≤
      (6:ℝ)^Fintype.card I * base (heavy q)^(heavy q) := by
    unfold base
    exact_mod_cast factorial_product q
  unfold weight
  rw [Real.finset_prod_rpow univ (fun i => ((q i).factorial : ℝ))
    (fun _ _ => Nat.cast_nonneg _)]
  apply (Real.rpow_le_rpow (prod_nonneg fun i _ => Nat.cast_nonneg _) h ha).trans
  have hbase := (base_pos (heavy q)).le
  rw [Real.mul_rpow (by positivity) (pow_nonneg hbase _),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 6),
      ← Real.rpow_natCast_mul hbase,
      mul_comm (Fintype.card I : ℝ) α, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
  have hpow : (heavy q : ℝ) * α ≤ (heavy q : ℝ) / 80 := by
    linarith only [mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) (heavy q))]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (small_cost ha') _)
    (Real.rpow_le_rpow_of_exponent_le (base_ge _) hpow)
    (Real.rpow_nonneg hbase _) (by positivity)

/-- Uniform matching absorption for any allowed Gevrey exponent. -/
theorem absorb (q : I → ℕ) (ha : 0 ≤ α) (ha' : α ≤ 1/80)
    (hk : 0 < k) (hd : heavy q ≤ Fintype.card I) (hmatch : k * heavy q ≤ 2*Q)
    (ht : t = 1 ∨ (t = k ∧ k ≤ Q)) :
    (weight q α * root t)^(2*k) ≤ (4:ℝ)^(2*k*Fintype.card I) * (gain Q : ℝ) := by
  have ht₀ : 0 ≤ root t := by unfold root; positivity
  calc
    _ ≤ ((2:ℝ)^Fintype.card I * branch (heavy q) * root t)^(2*k) :=
      pow_le_pow_left₀ (mul_nonneg (weight_nonneg q α) ht₀)
        (mul_le_mul_of_nonneg_right (weight_le q ha ha') ht₀) _
    _ = (2:ℝ)^(2*k*Fintype.card I) * (branch (heavy q) * root t)^(2*k) := by
      rw [mul_assoc, mul_pow, ← pow_mul, Nat.mul_comm (Fintype.card I) (2*k)]
    _ ≤ (2:ℝ)^(2*k*Fintype.card I) *
        ((2:ℝ)^(2*k*Fintype.card I) * (gain Q : ℝ)) :=
      mul_le_mul_of_nonneg_left (split_gain hk hd hmatch ht) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end Weights

/-- The paper's exponent for a forest, without a root-cycle saving. -/
theorem forest (q : Fin d → ℕ) (hH : heavy q = H) (hk : 0 < k)
    (hd : H ≤ d) (hmatch : k*H ≤ 2*Q) :
    (∏ i, ((q i).factorial : ℝ) ^ (1/1000 : ℝ)) ^ (2*k) ≤
      (4:ℝ)^(2*k*d) * (gain Q : ℝ) := by
  subst H
  have h := absorb q (α := 1/1000) (by norm_num) (by norm_num) hk
    (by simpa using hd) hmatch (t := 1) (Or.inl rfl)
  simpa [weight, root] using h

/-- The tree coefficient retains a power of k after the derivative
weights have been absorbed. The two parallel roots at k = 1 need
no root matching. -/
theorem tree (q : Fin d → ℕ) (hH : heavy q = H) (hk : 0 < k)
    (hd : H ≤ d) (hmatch : k*H ≤ 2*Q) (hroot : k ≤ Q ∨ k = 1) :
    (∏ i, ((q i).factorial : ℝ) ^ (1/1000 : ℝ)) ^ (2*k) *
      (k : ℝ) ^ (2 * (k : ℝ) / 40) ≤ (4:ℝ)^(2*k*d) * (gain Q : ℝ) := by
  subst H
  have ht : k = 1 ∨ (k = k ∧ k ≤ Q) := hroot.elim (fun h => Or.inr ⟨rfl, h⟩) Or.inl
  have h := absorb q (α := 1/1000) (by norm_num) (by norm_num) hk
    (by simpa using hd) hmatch ht
  rw [mul_pow, root, ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (1/40:ℝ) * ((2*k : ℕ) : ℝ) = 2 * (k:ℝ) / 40 by push_cast; ring,
    Fintype.card_fin] at h
  exact h

section MomentRoot

variable {Z D C B x : ℝ}

/-- Taking the actual 2k-th root. Here Z is the nonnegative moment, D
the dimension factor, C the cost per vertex, and x the factor to be
paid by the matching gain up to a constant B per vertex. -/
theorem take_root (hk : 0 < k) (hz : 0 ≤ Z) (hdim : 0 ≤ D) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hx : 0 ≤ x)
    (hm : Z * (gain Q : ℝ) ≤ D * C ^ (2*k*d))
    (hpaid : x^(2*k) ≤ B^(2*k*d) * (gain Q : ℝ)) :
    Z ^ (1/(2 * (k:ℝ)) : ℝ) * x ≤
      D ^ (1/(2 * (k:ℝ)) : ℝ) * (B*C)^d := by
  have hn : 2*k ≠ 0 := by omega
  have hr : (1/(2 * (k:ℝ)) : ℝ) = (((2*k : ℕ) : ℝ))⁻¹ := by
    rw [one_div, Nat.cast_mul, Nat.cast_ofNat]
  rw [hr]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hz hn,
    Real.rpow_inv_natCast_pow hdim hn, ← pow_mul, Nat.mul_comm d (2*k), mul_pow]
  apply (mul_le_mul_iff_left₀ (gain_pos Q)).mp
  calc
    _ ≤ Z * (B^(2*k*d) * (gain Q : ℝ)) * (gain Q : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpaid hz) (gain_pos Q).le
    _ = (Z * (gain Q : ℝ)) * (B^(2*k*d) * (gain Q : ℝ)) := by ring
    _ ≤ D * C^(2*k*d) * (B^(2*k*d) * (gain Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

/-- Moment estimate for the unweighted expression. Use t = 1 for a
frame test and t = k for a tree. The negative exponent is w(H). -/
theorem raw_moment (hk : 0 < k) (hd : H ≤ d) (hmatch : k*H ≤ 2*Q)
    (ht : t = 1 ∨ (t = k ∧ k ≤ Q))
    (hz : 0 ≤ Z) (hdim : 0 ≤ D) (hc : 0 ≤ C)
    (hm : Z * (gain Q : ℝ) ≤ D * C ^ (2*k*d)) :
    Z ^ (1/(2 * (k:ℝ)) : ℝ) ≤
      D ^ (1/(2 * (k:ℝ)) : ℝ) * (2*C)^d *
      base H ^ (-((H:ℝ)/80)) / root t := by
  have ht' : 0 < t := by rcases ht with h|⟨h,_⟩ <;> omega
  have hr : 0 < root t := by unfold root; positivity
  have hb : 0 < branch H := Real.rpow_pos_of_pos (base_pos H) _
  have h := take_root hk hz hdim hc (by norm_num) (mul_pos hb hr).le hm
    (split_gain hk hd hmatch ht)
  rw [Real.rpow_neg (base_pos H).le, ← div_eq_mul_inv, le_div_iff₀ hr,
    ← branch, le_div_iff₀ hb]
  rwa [mul_assoc, mul_comm (root t)]

/-- Moment estimate for a coefficient with its Gevrey weight included.
This is uniform over all finite vertex index types. -/
theorem weighted_moment {I : Type*} [Fintype I] (q : I → ℕ) {α : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/80) (hk : 0 < k)
    (hd : heavy q ≤ Fintype.card I) (hmatch : k * heavy q ≤ 2*Q)
    (ht : t = 1 ∨ (t = k ∧ k ≤ Q))
    (hz : 0 ≤ Z) (hdim : 0 ≤ D) (hc : 0 ≤ C)
    (hm : Z * (gain Q : ℝ) ≤ D * C ^ (2*k*Fintype.card I)) :
    Z ^ (1/(2 * (k:ℝ)) : ℝ) * weight q α ≤
      D ^ (1/(2 * (k:ℝ)) : ℝ) * (4*C)^(Fintype.card I) / root t := by
  have ht' : 0 < t := by rcases ht with h|⟨h,_⟩ <;> omega
  have hr : 0 < root t := by unfold root; positivity
  rw [le_div_iff₀ hr, mul_assoc]
  exact take_root hk hz hdim hc (by norm_num) (mul_nonneg (weight_nonneg q α) hr.le) hm
    (absorb q ha ha' hk hd hmatch ht)

end MomentRoot

section Coefficient

variable {I : Type*} [Fintype I] {C B θ Z D α : ℝ}

/-- Charge a bound of C^(q+1) times the factorial weight at each
vertex. The number of child edges is at most the number of vertices,
so the ordinary exponential factors contribute at most C^(2d). -/
theorem local_costs (q : I → ℕ) (c : I → ℝ) (hC : 1 ≤ C)
    (hq : ∑ i, q i ≤ Fintype.card I)
    (hc : ∀ i, |c i| ≤ C^(q i + 1) * ((q i).factorial : ℝ)^α) :
    |∏ i, c i| ≤ (C^2) ^ Fintype.card I * weight q α := by
  have hsum : (∑ i, (q i + 1)) ≤ 2 * Fintype.card I := by
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    omega
  rw [Finset.abs_prod]
  apply (prod_le_prod (fun i _ => abs_nonneg (c i)) (fun i _ => hc i)).trans
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hsum) (weight_nonneg q α)

/-- A trace with s occurrences, possibly including sampled diagonal
positions, has between 2kd and 4kd draws. The upper bound used here
also covers the sharper 3kd in the paper. -/
theorem occurrence_cost {s m : ℕ} (hs : m ≤ s) (hs' : s ≤ 2*m) (hB : 1 ≤ B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    (B*θ)^s ≤ (B^2*θ)^m := by
  rw [mul_pow, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ hB hs') (pow_le_pow_of_le_one hθ hθ' hs)
    (pow_nonneg hθ _) (by positivity)

/-- A full individual coefficient, including the factors from the
analytic expansion and the sampling scale. Z is the moment of the
unweighted atom. Choose t = k for the tree or t = 1 for the forest. -/
theorem coefficient (q : I → ℕ) (c : I → ℝ) {s : ℕ}
    (ha : 0 ≤ α) (ha' : α ≤ 1/80) (hk : 0 < k)
    (hq : ∑ i, q i ≤ Fintype.card I)
    (hmatch : k * heavy q ≤ 2*Q) (ht : t = 1 ∨ (t = k ∧ k ≤ Q))
    (hC : 1 ≤ C) (hc : ∀ i, |c i| ≤ C^(q i + 1) * ((q i).factorial : ℝ)^α)
    (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hs : 2*k*Fintype.card I ≤ s) (hs' : s ≤ 2*(2*k*Fintype.card I))
    (hz : 0 ≤ Z) (hdim : 0 ≤ D) (hm : Z * (gain Q : ℝ) ≤ D * (B*θ)^s) :
    |∏ i, c i| * Z ^ (1/(2 * (k:ℝ)) : ℝ) ≤
      D ^ (1/(2 * (k:ℝ)) : ℝ) * (4*C^2*B^2*θ)^(Fintype.card I) / root t := by
  have hpay := hm.trans (mul_le_mul_of_nonneg_left (occurrence_cost hs hs' hB hθ hθ') hdim)
  have hbound := weighted_moment q ha ha' hk ((heavy_le q).trans hq) hmatch ht
    hz hdim (by positivity) hpay
  calc
    _ ≤ (C^2)^Fintype.card I * weight q α * Z ^ (1/(2 * (k:ℝ)) : ℝ) :=
      mul_le_mul_of_nonneg_right (local_costs q c hC hq hc) (by positivity)
    _ = (C^2)^Fintype.card I * (Z ^ (1/(2 * (k:ℝ)) : ℝ) * weight q α) := by ring
    _ ≤ (C^2)^Fintype.card I *
      (D ^ (1/(2 * (k:ℝ)) : ℝ) * (4*(B^2*θ))^(Fintype.card I) / root t) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by simp only [mul_pow, div_eq_mul_inv]; ring

end Coefficient

end Fast.Gain
