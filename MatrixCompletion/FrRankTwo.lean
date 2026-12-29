import MatrixCompletion.FrUnitReal
import MatrixCompletion.FrExponent

/-! # Rank-two conclusions with only the classical field input

The antecedent asks for totally real fields of unbounded degree and
bounded root discriminants. No analytic or combinatorial input remains.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section

theorem fr_exponent_real (tower : FrUnit.RealTower) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n m d : ℕ}, 2 ≤ m → m ≤ n → FirstPositive n m 2 d →
      0 ≤ (scoreDimension n m 2:ℝ)-d ∧
      (scoreDimension n m 2:ℝ)-d ≤ K * min (m:ℝ) (((n:ℝ)+m)^((1:ℝ)/3)) :=
  fr_exponent tower.tower

theorem fr_exponent_ratio_real (tower : FrUnit.RealTower) {ε : ℝ} (hp : 0 < ε) :
    ∃ N : ℕ, ∀ {n m d : ℕ}, N ≤ n → 2 ≤ m → m ≤ n → FirstPositive n m 2 d →
      |(d:ℝ)/scoreDimension n m 2 - 1| < ε :=
  fr_exponent_ratio tower.tower hp

theorem fr_window_real (tower : FrUnit.RealTower) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} {δ : ℝ}, 2 ≤ m → m ≤ n → 0 ≤ δ → δ < 1 →
      2*(n:ℝ) ≤ -Real.log (1-δ) →
      -Real.log (1-δ) ≤ ((n:ℝ)+m)^2 / min (m:ℝ) (((n:ℝ)+m)^((1:ℝ)/3)) →
      let scale := (2*(n:ℝ)) * (1-δ)^((scoreDimension n m 2 : ℝ)⁻¹)
      c * scale ≤ budget .bernoulli n m 2 δ ∧
      budget .bernoulli n m 2 δ ≤ 4096 * Real.exp 34 * scale :=
  fr_window tower.tower

end
end MatrixCompletion.Nonadaptive
