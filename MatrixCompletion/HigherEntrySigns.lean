import MatrixCompletion.DeltaClassification
import MatrixCompletion.DeltaOneIidLower
import MatrixCompletion.NAIndependent

/-! # Hidden-sign obstructions for entrywise sampling at arbitrary success

One flat profile works for every design. For independent inclusions the
column permutation is chosen before sampling. For iid draws we average
the one-draw mass instead, so no cap on the draw count is needed.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k : ℕ} {δ b : ℝ}

open private floor_log from MatrixCompletion.NAIndependentTail in
private theorem miss_exp {x y : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2)
    (rate : (k:ℝ)*(2*x) ≤ y) : Real.exp (-y) ≤ (1-x)^k := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos (by linarith only [hh]) k),
    Real.log_exp,Real.log_pow]
  linarith only [rate,mul_le_mul_of_nonneg_left (floor_log hx hh) (Nat.cast_nonneg k)]

open private select_permutation from MatrixCompletion.NAIndependent in
private theorem entry_perm {w : Weight n m}
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hw : IsLaw w)
    (costw : cost w ≤ b) (cap : 2^20*b ≤ (n:ℝ)*m) (F : Geometry n m r) :
    ∃ σ, (n:ℝ)/4*Real.exp (-(256*b/((r:ℝ)*n))) ≤
      ∑ i, chance w (fun Ω => Disjoint Ω (rectangles F σ i)) := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have nn := (sum_nonneg (s:=univ) fun Ω _ => mul_nonneg (hw.1 Ω)
    (Nat.cast_nonneg Ω.card)).trans costw
  -- The permutation estimate only needs the size cap. Choose its free
  -- confidence parameter so that the logarithmic constraint holds exactly.
  let t := 2^20*b/((r:ℝ)*n)
  have h : 2^20*b ≤ entryRate n m r (((n:ℝ)+m)/Real.exp t) := by
    refine le_min (by simpa only [Nat.cast_mul] using cap) ?_
    rw [dimRate,div_div_cancel₀ (by positivity : (n:ℝ)+m ≠ 0),Real.log_exp,Nat.cast_mul]
    exact (mul_div_cancel₀ _ (by positivity : (r:ℝ)*n ≠ 0)).ge
  obtain ⟨σ,hs⟩ := select_permutation hr hrm hmn hw (by linarith only [nn,costw]) h F
  refine ⟨σ,le_trans ?_ hs⟩
  have many : (n:ℝ)/4 ≤ F.k := by
    linarith only [show (n:ℝ) ≤ 4*F.k by exact_mod_cast F.many]
  refine mul_le_mul many (miss_exp (by positivity) ?_ ?_) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [cap,nn]
  · have one : 1 ≤ (m:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
    have wd : (⌈(m:ℝ)/r⌉₊:ℝ) ≤ 2*((m:ℝ)/r) := by
      linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)]
    refine (mul_le_mul_of_nonneg_right wd (by positivity)).trans_eq ?_
    field_simp
    ring

/-- The logarithmic dependence on the long dimension holds for arbitrary
success, with a cap for independent inclusion. -/
theorem higher_bern_signs (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ok : Feasible .bernoulli n m r δ b) (cap : 2^20*b ≤ (n:ℝ)*m) :
    1-δ ≤ Real.exp (-(n:ℝ)/8*Real.exp (-(256*b/((r:ℝ)*n)))) := by
  have rp : 0 < r := by omega
  obtain ⟨G⟩ := geometry rp hrm hmn
  obtain ⟨_,plan⟩ := ok
  obtain ⟨w,hw,hi,hb,sol⟩ := plan _ (flat_realized (by omega) (by omega) (G.family 1))
  obtain ⟨F,good⟩ := sol.geometry_payoff rp hrm hmn
  obtain ⟨σ,mean⟩ := entry_perm hr hrm hmn hw hb cap F
  refine (good σ).trans ((sum_le_sum (fun Ω _ => mul_le_mul_of_nonneg_left
    (payoff_le_survival _ _) (hw.1 Ω))).trans ?_)
  exact (independent_survival hw hi (rectangles F σ) (rectangles_disj F σ)).trans
    (Real.exp_le_exp.mpr (by linarith only [mean]))

open private mean_power from MatrixCompletion.LevMean in
/-- A direct iid argument applies even to arbitrarily many repeated draws. -/
theorem higher_iid_signs (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    1-δ ≤ Real.exp (-(n:ℝ)/8*Real.exp (-(8*(k:ℝ)/((r:ℝ)*n)))) := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  obtain ⟨j,eq,P,A,good⟩ := ok
  have jk : k = j := Nat.cast_injective eq
  subst j
  by_cases big : 8 ≤ (r:ℝ)*n
  case neg =>
    have n2 : (2:ℝ) ≤ n := by exact_mod_cast hr.trans (hrm.trans hmn)
    have r4 : (r:ℝ) ≤ 4 := by
      linarith only [big,mul_le_mul_of_nonneg_left n2 (Nat.cast_nonneg (α:=ℝ) r)]
    have a := miss_exp (k:=k) (x:=1/(n:ℝ)) (y:=8*k/((r:ℝ)*n)) (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [n2])) (by
        field_simp
        linarith only [mul_le_mul_of_nonneg_left r4 (Nat.cast_nonneg (α:=ℝ) k)])
    refine (iid_row_bound rp hrm hmn P A good).trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.exp_pos (-(8*k/((r:ℝ)*n)))).le]
  let p := P (flat n m r)
  obtain ⟨F⟩ := rectangular_family rp (hrm.trans hmn) hrm (le_refl (1:ℝ))
  obtain ⟨G,avg⟩ := permute_family rp (hrm.trans hmn) hrm F p.prob p.mass
  rw [max_eq_left hmn] at avg
  let u (i : Fin G.k) := ∑ e ∈ G.cells i, p.prob e
  have many : (n:ℝ) ≤ 4*G.k := by exact_mod_cast (le_max_left n m).trans G.many
  have kp : (0:ℝ) < G.k := by linarith only [many,show (0:ℝ) < n by positivity]
  have upper (i) : u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have ub : (∑ i, u i)/G.k ≤ 4/((r:ℝ)*n) := by
    rw [div_le_iff₀ kp,mul_comm]
    exact avg
  have low := miss_exp (k:=k) (x:=(∑ i, u i)/G.k) (y:=8*k/((r:ℝ)*n))
    (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun e _ => p.nonneg e) kp.le)
    (ub.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [big]))) (by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ub (by norm_num))
        (Nat.cast_nonneg k)).trans_eq ?_
      ring)
  have lower : (n:ℝ)/4 * Real.exp (-(8*k/((r:ℝ)*n))) ≤ ∑ i, (1-u i)^k := by
    refine le_trans ?_ (mean_power kp u upper)
    exact mul_le_mul (by linarith only [many]) low (Real.exp_pos _).le kp.le
  have score (a) : ∃ S : CompactSVD (G.matrix a) r, scores S = flat n m r := by
    obtain ⟨S,h,_⟩ := G.admissible a
    exact ⟨S,scores_flat S np mp h⟩
  refine (iid_paired_bound P A rp good G.toPairedInputs _ score).trans (Real.exp_le_exp.mpr ?_)
  change -(∑ i, (1-u i)^k)/2 ≤ _
  linarith only [lower]

end
end MatrixCompletion.Nonadaptive
