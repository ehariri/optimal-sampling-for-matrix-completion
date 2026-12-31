import MatrixCompletion.FixHyper
import MatrixCompletion.FixRisk

/-! # The second moment forced by hidden active supports

Average the simultaneous coverage inequality over two independent
uniform supports. Fixed size turns the second moment into the square
of the sampling budget.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical
variable {n m a b k : ℕ} {α δ : ℝ} {w : Weight n m}

private theorem covered_count (ha : 1 < α) (hw : IsLaw w) (ok : HiddenSolves 1 α δ w)
    (pa : 2 ≤ a) (pb : 2 ≤ b) (sa : (n:ℝ) < α*a) (sb : (m:ℝ) < α*b)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hs : S.card = a) (ht : T.card = b) :
    (1-δ)*((a:ℝ)-1)*((b:ℝ)-1) ≤ ∑ Ω, w Ω * (activePairs S T Ω).card := by
  have ha' : 1 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  have h := ok.covers_active S T (card_pos.mp (by omega)) (card_pos.mp (by omega))
    ha (by rwa [hs]) (by rwa [ht])
  have cn : 0 ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ha')
  have dn : 0 ≤ (b:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hb')
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h cn) dn).trans
  rw [chance,sum_mul,sum_mul]
  refine sum_le_sum fun Ω _ => ?_
  by_cases cov : CoversActive S T Ω
  · rw [if_pos cov,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 Ω)
    have pair := activePairs_lower cov
    rw [hs,ht] at pair
    have eq := Nat.cast_le (α:=ℝ) |>.mpr pair
    rwa [Nat.cast_mul,Nat.cast_sub ha',Nat.cast_sub hb',Nat.cast_one] at eq
  · rw [if_neg cov,zero_mul,zero_mul]
    exact mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)

/-- The necessary pair-count inequality for every two support sizes
with strict slack, before optimizing either size. -/
theorem fix_average (hn : 2 ≤ n) (hm : 2 ≤ m) (ha : 1 < α)
    (hw : IsLaw w) (hk : Fixed w k) (ok : HiddenSolves 1 α δ w)
    (pa : 2 ≤ a) (pb : 2 ≤ b) (an : a ≤ n) (bm : b ≤ m)
    (sa : (n:ℝ) < α*a) (sb : (m:ℝ) < α*b) :
    (1-δ)*((a:ℝ)-1)*((b:ℝ)-1) ≤ (k:ℝ)^2 *
      (((a:ℝ)*(a-1))/(n*(n-1:ℝ))) * (((b:ℝ)*(b-1))/(m*(m-1:ℝ))) := by
  let U := (univ : Finset (Fin n)).powersetCard a
  let V := (univ : Finset (Fin m)).powersetCard b
  let P := (n.choose a : ℝ) * (m.choose b : ℝ)
  let X := ((a:ℝ)*(a-1))/(n*(n-1:ℝ))
  let Y := ((b:ℝ)*(b-1))/(m*(m-1:ℝ))
  have pp : 0 < P := mul_pos (by exact_mod_cast Nat.choose_pos an)
    (by exact_mod_cast Nat.choose_pos bm)
  apply le_of_mul_le_mul_left _ pp
  calc
    _ = ∑ _S ∈ U, ∑ _T ∈ V, (1-δ)*((a:ℝ)-1)*((b:ℝ)-1) := by
      simp [U,V,P,card_powersetCard,mul_assoc]
    _ ≤ ∑ S ∈ U, ∑ T ∈ V, ∑ Ω, w Ω * (activePairs S T Ω).card :=
      sum_le_sum fun S hs => sum_le_sum fun T ht =>
        covered_count ha hw ok pa pb sa sb S T (mem_powersetCard.mp hs).2
          (mem_powersetCard.mp ht).2
    _ = ∑ Ω, w Ω * ∑ S ∈ U, ∑ T ∈ V, ((activePairs S T Ω).card : ℝ) := by
      simp_rw [sum_comm (s:=V) (t:=univ)]
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ Ω, w Ω * (P * (k:ℝ)^2 * X * Y) := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases ne : w Ω = 0
      · simp [ne]
      rw [← hk Ω ne]
      exact mul_le_mul_of_nonneg_left (activePairs_sum_exact_le hn hm an bm Ω) (hw.1 Ω)
    _ = _ := by rw [← sum_mul,hw.2,one_mul]; simp only [X,Y,mul_assoc]

end
end MatrixCompletion.Nonadaptive
