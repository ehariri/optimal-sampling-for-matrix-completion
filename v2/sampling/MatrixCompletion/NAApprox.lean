import MatrixCompletion.LevPlan
import MatrixCompletion.LevRecovery

/-! # Recovery from upper bounds on the leverage scores

A factor α of extra total score on either axis costs a single factor α
in the sampling budget. Dividing the supplied scores by α before rounding
keeps each lifted dimension at most twice the original dimension.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Sampling

variable {n m r k : ℕ} {α : ℝ}

private theorem approx_frame (hn : 0 < n) (hr : 0 < r) (ha : 1 ≤ α)
    (U : Mat n r) (u : Fin n → ℝ) (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ α*r) :
    let c := counts r (fun i => u i/α)
    (n ≤ total c ∧ total c ≤ 2*n) ∧
      ∀ a, ∑ j, ((splitMat c * U) a j)^2 ≤ (2*α)*r/total c := by
  let c := counts r (fun i => u i/α)
  have ap : 0 < α := zero_lt_one.trans_le ha
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < α*r := by positivity
  have round (i) : (n:ℝ)/(α*r)*u i ≤ c i ∧ (c i:ℝ) ≤ (n:ℝ)/(α*r)*u i + 1 := by
    have eq : (n:ℝ)/(α*r)*u i = n * (u i/α) / r := by field_simp
    have nonneg : 0 ≤ u i := (lev_nonneg U i).trans (hu i)
    have nn : (0:ℝ) ≤ n * (u i/α) / r := by positivity
    unfold c counts
    rw [eq,Nat.cast_max,Nat.cast_one]
    exact ⟨(Nat.le_ceil _).trans (le_max_right _ _),
      max_le (le_add_of_nonneg_left nn) (Nat.ceil_lt_add_one nn).le⟩
  have lower : n ≤ total c := by
    simpa [total] using sum_le_sum (s := univ) fun i _ =>
      (show 1 ≤ c i from le_max_left _ _)
  have upper : (total c:ℝ) ≤ 2*n := by
    have h := sum_le_sum (s := univ) fun i _ => (round i).2
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Nat.cast_sum] at h
    have t := mul_le_mul_of_nonneg_left su (show 0 ≤ (n:ℝ)/(α*r) by positivity)
    rw [div_mul_cancel₀ _ pos.ne'] at t
    unfold total
    linarith only [h,t]
  refine ⟨⟨lower,by exact_mod_cast upper⟩,?_⟩
  intro a
  let i := idx c a
  have cp : (0:ℝ) < c i := by exact_mod_cast (show 1 ≤ c i from le_max_left _ _)
  have tp : (0:ℝ) < total c := by exact_mod_cast hn.trans_le lower
  simp only [split_mul,mul_pow,← mul_sum]
  change (√(1/(c i:ℝ)))^2 * lev U i ≤ _
  rw [Real.sq_sqrt (by positivity),one_div,inv_mul_eq_div]
  calc
    _ ≤ α*r/n := by
      apply (div_le_div_iff₀ cp np).mpr
      have h := (mul_le_mul_of_nonneg_left (hu i) (show 0 ≤ (n:ℝ)/(α*r) by positivity)).trans
        (round i).1
      rw [div_mul_eq_mul_div,div_le_iff₀ pos] at h
      linarith only [h]
    _ ≤ _ := by
      apply (div_le_div_iff₀ np tp).mpr
      linarith only [mul_le_mul_of_nonneg_left upper pos.le]

private theorem approx_budget {N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (tall : m ≤ n) (ha : 1 ≤ α) (hN : n ≤ N ∧ N ≤ 2*n) (hM : m ≤ M ∧ M ≤ 2*m)
    (rate : (2:ℝ)^43 * α * r * n * Real.log ((n:ℝ)+m) ≤ k) :
    1099511627776 * (2*α) * r * (max N M : ℕ) * Real.log ((N:ℝ)+M) ≤ k := by
  have ap : 0 < α := zero_lt_one.trans_le ha
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (by omega : 2 ≤ n+m)
  have lo : (2:ℝ) ≤ (N:ℝ)+M := by exact_mod_cast (by omega : 2 ≤ N+M)
  have hi : (N:ℝ)+M ≤ 2*((n:ℝ)+m) := by exact_mod_cast (by omega : N+M ≤ 2*(n+m))
  have log_bound : Real.log ((N:ℝ)+M) ≤ 2 * Real.log ((n:ℝ)+m) := by
    refine (Real.log_le_log (by linarith) hi).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), two_mul]
    exact add_le_add (Real.log_le_log (by norm_num) two) le_rfl
  have dim : max N M ≤ 2 * n := by omega
  have log_nn := Real.log_nonneg (show (1:ℝ) ≤ (N:ℝ)+M by linarith)
  calc
    _ ≤ 1099511627776 * (2*α) * r * (2 * (n:ℝ)) * (2 * Real.log ((n:ℝ)+m)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast dim) (by positivity))
        log_bound log_nn (by positivity)
    _ = (2:ℝ)^43 * α * r * n * Real.log ((n:ℝ)+m) := by ring
    _ ≤ k := rate

open private split_entry from MatrixCompletion.LevRecovery in
/-- Independent draws from rounded upper bounds on the scores recover
a fixed target by ordinary nuclear-norm minimization. The upper bounds
are nonnegative because they dominate the true leverage scores. -/
theorem approximate_product_recovery {X : Mat n m} (S : CompactSVD X r)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (tall : m ≤ n) (ha : 1 ≤ α)
    (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : ∀ i, (scores S).1 i ≤ u i) (hv : ∀ j, (scores S).2 j ≤ v j)
    (su : ∑ i, u i ≤ α*r) (sv : ∑ j, v j ≤ α*r)
    (rate : (2:ℝ)^43 * α * r * n * Real.log ((n:ℝ)+m) ≤ k) :
    1 - ((n:ℝ)+m)⁻¹^3 ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (productPlan hn hm r (fun i => u i/α, fun j => v j/α)).prob (x t) else 0 := by
  let c := counts r (fun i => u i/α)
  let d := counts r (fun j => v j/α)
  let A := splitMat c
  let B := splitMat d
  have hA : A.transpose * A = 1 := split_gram c (fun i => show 1 ≤ c i from le_max_left _ _)
  have hB : B.transpose * B = 1 := split_gram d (fun j => show 1 ≤ d j from le_max_left _ _)
  let Y := A * X * B.transpose
  let T : CompactSVD Y r := {
    U := A * S.U
    V := B * S.V
    σ := S.σ
    orthU := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
        hA, Matrix.one_mul, S.orthU]
    orthV := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.transpose,
        hB, Matrix.one_mul, S.orthV]
    positive := S.positive
    reconstruct := by
      refine (congrArg (fun Z => A * Z * B.transpose) S.reconstruct).trans ?_
      simp only [Matrix.transpose_mul, Matrix.mul_assoc] }
  obtain ⟨nc,hl⟩ := approx_frame hn hr ha S.U u hu su
  obtain ⟨md,hright⟩ := approx_frame hm hr ha S.V v hv sv
  have hi : Incoherent T (2*α) := ⟨hl,hright⟩
  have hN := hn.trans_le nc.1
  have hM := hm.trans_le md.1
  have hY := recovery_with_replacement T hN hM hr (by linarith only [ha] : 1 ≤ 2*α) hi
    (approx_budget hn hm tall ha nc md rate)
  have dim : (n:ℝ)+m ≤ (total c:ℝ)+total d :=
    add_le_add (by exact_mod_cast nc.1) (by exact_mod_cast md.1)
  refine le_trans (sub_le_sub_left (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) dim) 3) 1) (hY.trans ?_)
  refine iid_pushforward hN hM (idx c) (idx d) c d (idx_card c) (idx_card d)
    (fun Ω => UniqueRecovery Ω Y) (fun Ω => UniqueRecovery Ω X) ?_
  intro f hit
  refine recovery_pullback hA hB (Prod.map (idx c) (idx d)) f ?_ hit
  intro Z e hz
  change Z (idx c e.1) (idx d e.2) = X (idx c e.1) (idx d e.2) at hz
  dsimp only [A, B]
  rw [split_entry, split_entry, hz]

end MatrixCompletion.Nonadaptive
