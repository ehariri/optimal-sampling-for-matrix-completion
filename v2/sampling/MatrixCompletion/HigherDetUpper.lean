import MatrixCompletion.HigherDetUpperList

/-! # The deterministic rank-two classification for every positive success -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m p : ℕ} {δ t : ℝ}

namespace HigherDet

private theorem nonzero_score {u : Fin n → ℝ} (su : ∑ i, u i = 2) : ∃ i, 0 < u i := by
  by_contra! bad
  have := sum_nonpos (s := univ) (fun i _ => bad i)
  linarith only [su,this]

/-- The graph costs at most 771 rate units. The full row and column
add at most two more. The mask depends only on the score vectors. -/
theorem graph_feasible (hm : 0 < m) (hmn : m ≤ n) (hp : 0 < p)
    (hq : 1-δ ≤ 1/(2:ℝ)^(3*p+4)) :
    Feasible .deterministic n m 2 δ (773 * graphRate n m p) := by
  refine ⟨0,?_⟩
  intro z hz
  obtain ⟨X,P,rfl⟩ := hz
  have su : ∑ i, lev P.U i = 2 := by simpa using sum_lev P.U P.orthU
  have sv : ∑ j, lev P.V j = 2 := by simpa using sum_lev P.V P.orthV
  obtain ⟨i,hi⟩ := nonzero_score su
  obtain ⟨j,hj⟩ := nonzero_score sv
  obtain ⟨H,budget,g⟩ := hit_graph hm hmn hp (lev_nonneg P.U) (lev_nonneg P.V) su sv
  let T := enriched H i j
  refine ⟨point T,point_law _,⟨T,rfl⟩,?_,?_⟩
  · rw [point_cost]
    let R : Sample n m := {i} ×ˢ univ
    let C : Sample n m := univ ×ˢ {j}
    have b : T.card ≤ H.card + m + n := by
      have hr : R.card = m := by simp [R]
      have hc : C.card = n := by simp [C]
      have s := card_union_le H R
      have s' : T.card ≤ (H ∪ R).card + C.card := card_union_le _ _
      omega
    have bc : (T.card:ℝ) ≤ H.card + (m:ℝ) + n := by exact_mod_cast b
    linarith only [bc,budget,graphRate_ge n m p,show (m:ℝ) ≤ n by exact_mod_cast hmn]
  · exact list_solves T (by positivity : 0 < 2^(3*p+4)) (by simpa using hq)
      (graph_list g hi hj)

theorem graph_scale (hn : 0 < n) (hp : 0 < p) (ht : 0 < t) (small : t ≤ 16*p) :
    graphRate n m p ≤ 16*((↑(n*m):ℝ)/t + n*(1+max 0 (Real.log (n/t)))) := by
  have first : (n:ℝ)*m/p ≤ 16*((↑(n*m):ℝ)/t) := by
    rw [Nat.cast_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
    linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ (n:ℝ)*m by positivity)]
  have ratio : (n:ℝ)/p ≤ 16*(n/t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
    linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) n)]
  have l := Real.log_le_log (by positivity : 0 < (n:ℝ)/p) ratio
  rw [Real.log_mul (by norm_num) (by positivity)] at l
  have bound : logFactor n p ≤ 16*(1+max 0 (Real.log (n/t))) := by
    have step : Real.log (n/t) ≤ max 0 (Real.log (n/t)) := le_max_right _ _
    have nonneg : 0 ≤ max 0 (Real.log (n/t)) := le_max_left _ _
    have log16 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    rw [logFactor,← le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [l,step,nonneg,log16]
  unfold graphRate
  linarith only [first,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) n)]

theorem choose_seeds (hu : δ < 1) (large : 16 ≤ 1-Real.log (1-δ)) :
    ∃ p : ℕ, 0 < p ∧ 1-Real.log (1-δ) ≤ 16*p ∧ 1-δ ≤ 1/(2:ℝ)^(3*p+4) := by
  let t := 1-Real.log (1-δ)
  let p := ⌊t/8⌋₊
  change 16 ≤ t at large
  have lo : t/8 < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (p:ℝ) ≤ t/8 := Nat.floor_le (by linarith only [large])
  have pos : (0:ℝ) < p := by linarith only [large,lo]
  refine ⟨p,by exact_mod_cast pos,by change t ≤ _; linarith only [large,lo],?_⟩
  apply (Real.log_le_log_iff (sub_pos.mpr hu) (by positivity)).mp
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow]
  have lg := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α := ℝ) (3*p+4))
  push_cast at lg ⊢
  unfold t at large hi
  linarith only [lg,large,hi]

end HigherDet

open HigherDet

private theorem det_enlarge {b c : ℝ} (feas : Feasible .deterministic n m 2 δ b)
    (h : b ≤ c) : Feasible .deterministic n m 2 δ c := by
  obtain ⟨k,plan⟩ := feas
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨w,law,allow,bound,ok⟩ := plan z hz
  exact ⟨w,law,allow,bound.trans h,ok⟩

/-- A deterministic mask achieving the rank-two rate for every positive
success level, with randomization used only to guess from a finite list. -/
theorem det_two_upper (hm : 2 ≤ m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    Feasible .deterministic n m 2 δ (2^14 * detTwoRate n m δ) := by
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have full := full_feasible .deterministic np mp 2 hd
  let t := 1-Real.log (1-δ)
  have tp : 0 < t := by
    have h := Real.log_nonpos (sub_pos.mpr hu).le (sub_le_self 1 hd)
    unfold t
    linarith only [h]
  let Z := (↑(n*m):ℝ)/t + n*(1+max 0 (Real.log (n/t)))
  change Feasible _ _ _ _ _ (2^14 * min (↑(n*m):ℝ) Z)
  have c0 : 0 ≤ (↑(n*m):ℝ) := by positivity
  rcases le_total (↑(n*m):ℝ) Z with h|h
  · rw [min_eq_left h]
    exact det_enlarge full (by linarith only [c0])
  rw [min_eq_right h]
  by_cases large : 16 ≤ t
  · obtain ⟨p,hp,small,q⟩ := choose_seeds hu large
    have cmp : graphRate n m p ≤ 16*Z := graph_scale np hp tp small
    have nn : 0 ≤ Z := by unfold Z; positivity
    exact det_enlarge (graph_feasible mp hmn hp q) (by linarith only [cmp,nn])
  have low : (↑(n*m):ℝ) ≤ 16*((↑(n*m):ℝ)/t) := by
    rw [← mul_div_assoc,le_div_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge large) c0]
  have first : (↑(n*m):ℝ)/t ≤ Z := le_add_of_nonneg_right (by positivity)
  exact det_enlarge full (by linarith only [low,first,c0])

/-- Matching minimax bounds, uniform in both dimensions and the success level. -/
theorem det_two_all (hm : 2 ≤ m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    detTwoRate n m δ / 64 ≤ budget .deterministic n m 2 δ ∧
      budget .deterministic n m 2 δ ≤ 2^14 * detTwoRate n m δ := by
  have lb : ∀ x ∈ {x | Feasible .deterministic n m 2 δ x}, detTwoRate n m δ / 64 ≤ x :=
    fun _ hx => det_two_lower hm hmn hd hu hx
  exact ⟨det_two_budget_lower hm hmn hd hu,
    csInf_le ⟨_,fun x hx => lb x hx⟩ (det_two_upper hm hmn hd hu)⟩

end
end MatrixCompletion.Nonadaptive
