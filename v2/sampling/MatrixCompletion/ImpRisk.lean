import MatrixCompletion.DeltaRisk
import MatrixCompletion.ImpFamily
import MatrixCompletion.NAHiddenBase

/-! # Observations required on a hidden rank-one support

One unknown sign per row bounds success by the fraction of rows observed
on the support. A mask disjoint from the support reveals no information
about the common positive scale, even when the mask is nonempty.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m : ℕ} {α δ : ℝ} {w : Weight n m}

/-- Number of rows with at least one observation in the given columns. -/
def impHits (Ω : Sample n m) (T : Finset (Fin m)) : ℝ :=
  ∑ i : Fin n, if Disjoint (observed Ω {i}) T then (0:ℝ) else 1

private def supportReward (F : PairedInputs n m) (T : Finset (Fin m))
    (Ω : Sample n m) : ℝ :=
  if ∀ i : Fin n, Disjoint (observed Ω {i}) T then 0 else survival F.cells Ω

private theorem reward_bound (F : PairedInputs n m) (T : Finset (Fin m))
    (e : Fin F.k ≃ Fin n) (cells : ∀ i, F.cells i = ({e i} : Finset (Fin n)) ×ˢ T)
    (Ω : Sample n m) : supportReward F T Ω * n ≤ impHits Ω T := by
  let miss (i : Fin n) := Disjoint (observed Ω {i}) T
  let J := univ.filter miss
  let H := univ.filter (fun i => ¬ miss i)
  have count : impHits Ω T = (H.card : ℝ) := by
    calc
      _ = ∑ i, if ¬ miss i then (1:ℝ) else 0 := by
        unfold impHits
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : miss i <;> simp [hi,show Disjoint (observed Ω {i}) T = miss i from rfl]
      _ = _ := by rw [← sum_filter]; simp [H]
  rw [count, supportReward]
  split
  · rw [zero_mul]; positivity
  next hex =>
    obtain ⟨i,hi⟩ := not_forall.mp hex
    have hp : 1 ≤ H.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have part : J.card + H.card = n := by
      simpa only [card_univ,Fintype.card_fin] using
        filter_card_add_filter_neg_card_eq_card (s:=univ) miss
    have surv : survival F.cells Ω = (1/2 : ℝ)^J.card := by
      calc
        _ = ∏ i, if miss i then (1/2:ℝ) else 1 := by
          unfold survival
          rw [← Equiv.prod_comp e (fun i => if miss i then (1/2:ℝ) else 1)]
          refine prod_congr rfl fun j _ => ?_
          have eq : Disjoint Ω (F.cells j) ↔ miss (e j) := by
            rw [cells,disjoint_observed,disjoint_comm]
          by_cases d : miss (e j) <;> simp [eq,d]
        _ = _ := by rw [← prod_filter,prod_const]
    have low : n ≤ 2^J.card * H.card := by
      calc
        n = J.card * 1 + H.card := by omega
        _ ≤ J.card * H.card + H.card := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
        _ = (J.card + 1) * H.card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    rw [surv,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast low

open private target_ne_zero changeScale avoid_atoms marginal_sum from MatrixCompletion.DeltaRisk in
/-- A common scale annihilates the success probability whenever all
observations miss the support. The other records are handled by sign flips. -/
private theorem hidden_reward (ok : HiddenSolves 1 α δ w) (T : Finset (Fin m))
    (F : HiddenFamily n m 1 α) (zero : ∀ b i j, j ∉ T → F.matrix b i j = 0) :
    1 - δ ≤ ∑ Ω, w Ω * supportReward F.toPairedInputs T Ω := by
  letI := F.count
  letI := F.inhabited
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨c,hc,h0⟩ := avoid_atoms A F.matrix fun b =>
    target_ne_zero one_pos (F.admissible b).choose
  let hit (t : β) (b : F.states) : ℝ :=
    (A t (sampleProj (f t) (c • F.matrix b)) : Measure (Mat n m)).real {c • F.matrix b}
  let N : ℝ := Fintype.card F.states
  let g := supportReward F.toPairedInputs T
  have each (t : β) : (∑ b, hit t b) ≤ N * g (f t) := by
    unfold g supportReward
    split
    next empty =>
      have obs (b : F.states) : sampleProj (f t) (c • F.matrix b) = 0 := by
        ext i j
        by_cases he : (i,j) ∈ f t
        · have hj : j ∉ T := disjoint_left.mp (empty i)
            (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨he,mem_singleton_self i⟩,rfl⟩)
          simp [sampleProj,he,zero b i j hj]
        · simp [sampleProj,he]
      simp only [hit,obs,h0,sum_const_zero,mul_zero,le_refl]
    exact paired_success F.toPairedInputs _ (A t) hc
  have input (b : F.states) : 1 - δ ≤ ∑ t, p t * hit t b := by
    obtain ⟨S,hS,_⟩ := F.admissible b
    have h : (∑ t, p t * (1 - hit t b)) ≤ δ := hA _ (changeScale S hc) hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have hpN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hpN
  calc
    _ = ∑ _ : F.states, (1 - δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ b, ∑ t, p t * hit t b := sum_le_sum fun b _ => input b
    _ = ∑ t, p t * ∑ b, hit t b := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * (N * g (f t)) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hp t)
    _ = N * ∑ Ω, w Ω * g Ω := by
      rw [← marginal_sum f p law g, mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- Success requires observing the hidden column support in at least
the same fraction of the rows, in expectation. -/
theorem imp_risk (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hw : IsLaw w) (ok : HiddenSolves 1 α δ w)
    (T : Finset (Fin m)) (ht : T.card = ⌈(m:ℝ)/α⌉₊) :
    (1-δ)*n ≤ ∑ Ω, w Ω * impHits Ω T := by
  obtain ⟨F,⟨e,cells⟩,zero⟩ := imp_family hn hm hmn ha T ht
  refine (mul_le_mul_of_nonneg_right (hidden_reward ok T F zero) (Nat.cast_nonneg n)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun Ω _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (reward_bound _ T e cells Ω) (hw.1 Ω)

/-- The expected number of rows missed on any support is at most δn. -/
theorem imp_miss_sharp (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hw : IsLaw w) (ok : HiddenSolves 1 α δ w)
    (T : Finset (Fin m)) (ht : T.card = ⌈(m:ℝ)/α⌉₊) :
    (∑ Ω, w Ω * ((n:ℝ) - impHits Ω T)) ≤ δ*n := by
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hw.2, one_mul]
  linarith only [imp_risk hn hm hmn ha hw ok T ht]

end
end MatrixCompletion.Nonadaptive
