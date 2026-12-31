import MatrixCompletion.RectDecision

/-! # Information and risk in leverage-score sampling

The only input to the choice of the entry law is the pair of leverage vectors.
One law is used for every draw. The decoder receives those same vectors, the
ordered record, and the revealed values. It may use private randomness.
-/
namespace MatrixCompletion.Leverage
noncomputable section
open Finset Minimax Classical

variable {n m r k : ℕ} {X : Mat n m}

abbrev Scores (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)

/-- Unnormalized diagonal entries of the two orthogonal projections. -/
def scores (S : CompactSVD X r) : Scores n m :=
  (fun i => ∑ j, (S.U i j)^2, fun i => ∑ j, (S.V i j)^2)

private theorem proj_fixes {Y : Mat n m} {t : ℕ}
    (S : CompactSVD Y r) (T : CompactSVD Y t) :
    S.U * S.U.transpose * T.U = T.U := by
  let P := S.U * S.U.transpose
  have act : P * Y = Y := by
    rw [S.reconstruct]
    dsimp [P]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S.U S.U.transpose S.U,
      S.orthU, Matrix.mul_one]
  have cancel : P * Y * T.V = Y * T.V := congrArg (fun Z : Mat n m => Z * T.V) act
  rw [show P * Y * T.V = P * (Y * T.V) from Matrix.mul_assoc _ _ _] at cancel
  have yv : Y * T.V = T.U * Matrix.diagonal T.σ := by
    conv_lhs => lhs; rw [T.reconstruct]
    rw [Matrix.mul_assoc, T.orthV, Matrix.mul_one]
  rw [yv, ← Matrix.mul_assoc] at cancel
  ext i j
  apply mul_right_cancel₀ (T.positive j).ne'
  simpa only [P, Matrix.mul_diagonal] using congrFun (congrFun cancel i) j

private theorem proj_unique {Y : Mat n m} {t : ℕ}
    (S : CompactSVD Y r) (T : CompactSVD Y t) :
    S.U * S.U.transpose = T.U * T.U.transpose := by
  have h₁ : S.U * S.U.transpose * (T.U * T.U.transpose) = T.U * T.U.transpose := by
    rw [← Matrix.mul_assoc, proj_fixes S T]
  have h₂ : T.U * T.U.transpose * (S.U * S.U.transpose) = S.U * S.U.transpose := by
    rw [← Matrix.mul_assoc, proj_fixes T S]
  have h := congrArg Matrix.transpose h₂
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h
  exact h.symm.trans h₁

private def swapSVD (S : CompactSVD X r) : CompactSVD X.transpose r :=
  ⟨S.V, S.U, S.σ, S.orthV, S.orthU, S.positive, by
    conv_lhs => rw [S.reconstruct]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Even with repeated singular values the oracle cannot encode a choice of basis. -/
theorem scores_unique {t : ℕ} (S : CompactSVD X r) (T : CompactSVD X t) :
    scores S = scores T := by
  apply Prod.ext
  · funext i
    simpa only [scores, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrFun (congrFun (proj_unique S T) i) i
  · funext i
    simpa only [scores, swapSVD, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrFun (congrFun (proj_unique (swapSVD S) (swapSVD T)) i) i

def flat (n m r : ℕ) : Scores n m := (fun _ => (r:ℝ)/n, fun _ => (r:ℝ)/m)

private theorem saturated (U : Mat n r) (gram : U.transpose * U = 1) (hn : 0 < n)
    (h : ∀ i, ∑ j, (U i j)^2 ≤ 1 * r / n) :
    (fun i => ∑ j, (U i j)^2) = fun _ => (r:ℝ)/n := by
  simp only [one_mul] at h
  have eq : (∑ i, ∑ j, (U i j)^2) = ∑ _ : Fin n, (r:ℝ)/n := by
    have cols (j : Fin r) : (∑ i, (U i j)^2) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, Matrix.one_apply_eq]
        using congrFun (congrFun gram j) j
    rw [sum_comm]
    simp only [cols, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  exact funext fun i => (sum_eq_sum_iff_of_le (fun j _ => h j)).mp eq i (mem_univ _)

/-- All members of any incoherence-one family give exactly the same oracle answers. -/
theorem scores_flat (S : CompactSVD X r) (hn : 0 < n) (hm : 0 < m)
    (hi : Incoherent S 1) : scores S = flat n m r :=
  Prod.ext (saturated S.U S.orthU hn hi.1) (saturated S.V S.orthV hm hi.2)

/-- An arbitrary joint probability mass function on positions. -/
structure Law (n m : ℕ) where
  prob : Entry n m → ℝ
  nonneg : ∀ e, 0 ≤ prob e
  mass : ∑ e, prob e = 1

abbrev Plan (n m : ℕ) := Scores n m → Law n m
abbrev Decoder (n m k : ℕ) := Scores n m → RectDecoder (Fin k → Entry n m) n m

/-- Every occurrence in a record counts as one draw, including repetitions. -/
def error (P : Plan n m) (A : Decoder n m k) (S : CompactSVD X r) : ℝ :=
  rectRecordRisk univ (fun x => univ.image x)
    (fun x => ∏ t, (P (scores S)).prob (x t)) (A (scores S)) X

def scale (n m r : ℕ) : ℝ := (r:ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m)

/-- The same score-dependent plan and decoder must work for every target. -/
def budgets (n m r : ℕ) : Set ℝ :=
  {b | ∃ k : ℕ, b = k ∧ ∃ (P : Plan n m) (A : Decoder n m k),
    ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ 1/10}

def minimax (n m r : ℕ) : ℝ := sInf (budgets n m r)

end
end MatrixCompletion.Leverage
