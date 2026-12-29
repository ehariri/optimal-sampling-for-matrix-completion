import MatrixCompletion.SamplingRecovery
import MatrixCompletion.LevIsometry
import MatrixCompletion.LevSplit
import MatrixCompletion.LevPush

/-! # Exact recovery under independent product sampling

Split each coordinate according to its leverage, apply uniform sampling
to the enlarged matrix and project the draws to their original indices.
The estimator uses the ordinary nuclear norm on the original matrix.
-/

namespace MatrixCompletion.Leverage
open Finset Classical Sampling

private theorem split_budget {n m N M r k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : n ≤ N ∧ N ≤ 2*n) (hM : m ≤ M ∧ M ≤ 2*m)
    (rate : 8796093022208 * (r : ℝ) * (max n m : ℕ) * Real.log ((n : ℝ)+m) ≤ k) :
    1099511627776 * 2 * (r : ℝ) * (max N M : ℕ) * Real.log ((N : ℝ)+M) ≤ k := by
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (by omega : 2 ≤ n+m)
  have lo : (2:ℝ) ≤ (N:ℝ)+M := by exact_mod_cast (by omega : 2 ≤ N+M)
  have hi : (N:ℝ)+M ≤ 2*((n:ℝ)+m) := by exact_mod_cast (by omega : N+M ≤ 2*(n+m))
  have log_bound : Real.log ((N:ℝ)+M) ≤ 2 * Real.log ((n:ℝ)+m) := by
    refine (Real.log_le_log (by linarith) hi).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), two_mul]
    exact add_le_add (Real.log_le_log (by norm_num) two) le_rfl
  have dim : (max N M : ℕ) ≤ 2 * max n m := by omega
  have log_nn := Real.log_nonneg (show (1:ℝ) ≤ (N:ℝ)+M by linarith)
  calc
    _ ≤ 1099511627776 * 2 * (r:ℝ) * (2 * (max n m : ℕ)) *
        (2 * Real.log ((n:ℝ)+m)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast dim) (by positivity))
        log_bound log_nn (by positivity)
    _ = 8796093022208 * (r:ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m) := by ring
    _ ≤ k := rate

private theorem split_entry {n m : ℕ} (c : Fin n → ℕ) (d : Fin m → ℕ)
    (Y : Mat n m) (a : Fin (total c)) (b : Fin (total d)) :
    (splitMat c * Y * (splitMat d).transpose) a b =
      (√(1 / (c (idx c a) : ℝ)) * Y (idx c a) (idx d b)) *
        √(1 / (d (idx d b) : ℝ)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, split_mul]
  simp [splitMat, mul_ite]

/-- A fixed real matrix of any positive rank is the unique minimizer with
high probability. Each draw chooses its two coordinates independently,
with probabilities proportional to their replication counts. -/
theorem product_recovery {n m r k : ℕ} {X : Mat n m} (S : CompactSVD X r)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (rate : 8796093022208 * (r : ℝ) * (max n m : ℕ) * Real.log ((n : ℝ)+m) ≤ k) :
    1 - ((n:ℝ)+m)⁻¹^3 ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (((copies S.U (x t).1 : ℝ) / total (copies S.U)) *
        ((copies S.V (x t).2 : ℝ) / total (copies S.V))) else 0 := by
  let c := copies S.U
  let d := copies S.V
  let A := splitMat c
  let B := splitMat d
  have hA : A.transpose * A = 1 := split_gram c (copies_pos S.U)
  have hB : B.transpose * B = 1 := split_gram d (copies_pos S.V)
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
  have hi : Incoherent T 2 := ⟨split_leverage S.U S.orthU hr hn,
    split_leverage S.V S.orthV hr hm⟩
  have nc := total_bounds S.U S.orthU hr
  have md := total_bounds S.V S.orthV hr
  have hN := hn.trans_le nc.1
  have hM := hm.trans_le md.1
  have hY := recovery_with_replacement T hN hM hr (by norm_num : (1:ℝ) ≤ 2) hi
    (split_budget hn hm nc md rate)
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

/-- The constant-error version, including a single entry. -/
theorem product_recovery_90 {n m r k : ℕ} {X : Mat n m} (S : CompactSVD X r)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (rate : 8796093022208 * (r : ℝ) * (max n m : ℕ) * Real.log ((n : ℝ)+m) ≤ k) :
    (9:ℝ)/10 ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (((copies S.U (x t).1 : ℝ) / total (copies S.U)) *
        ((copies S.V (x t).2 : ℝ) / total (copies S.V))) else 0 := by
  by_cases large : 3 ≤ n+m
  · have dim : (3:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast large
    have tail := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) dim) 3
    exact le_trans (by linarith only [tail]) (product_recovery S hn hm hr rate)
  have eqn : n = 1 := by omega
  have eqm : m = 1 := by omega
  subst n m
  have kp : 0 < k := by
    have lg : 0 < Real.log ((1:ℕ)+(1:ℝ)) := Real.log_pos (by norm_num)
    have kp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) rate
    exact_mod_cast kp
  have full (x : Fin k → Entry 1 1) : univ.image x = univ := by
    apply eq_univ_of_forall
    exact fun e => mem_image.mpr ⟨⟨0,kp⟩,mem_univ _,Subsingleton.elim _ e⟩
  have mass (U : Mat 1 r) (i : Fin 1) : (copies U i:ℝ) / total (copies U) = 1 := by
    have pos : 0 < (copies U 0:ℝ) := by exact_mod_cast copies_pos U 0
    rw [Subsingleton.elim i 0, total, Fin.sum_univ_one, div_self pos.ne']
  simp only [full, if_pos (uniqueRecovery_univ X), mass, mul_one, prod_const_one]
  norm_num [Entry]

end MatrixCompletion.Leverage
