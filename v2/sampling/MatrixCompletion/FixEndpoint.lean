import MatrixCompletion.DeltaOneClass
import MatrixCompletion.ImpEndpoint

/-! # Fixed-size rank-one designs at the exact-score and zero-success endpoints -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

variable {n m k : ℕ} {δ b α : ℝ}

private theorem blind_count (hm : 0 < m) (hmn : m ≤ n)
    (h : BlindFeasible .fixed n m 1 1 δ b) :
    ∃ j : ℕ, (j:ℝ) ≤ b ∧ 1-δ ≤ bitSuccess (n+m-1) j := by
  obtain ⟨j,w,law,fixed,bnd,β,fin,f,p,hp,mass,record,A,ok⟩ := h
  have sol : Solves 1 δ (flat n m 1) w := by
    refine ⟨β,fin,f,p,hp,mass,record,A,?_⟩
    intro X S hs
    apply ok X S
    change (∀ i, (scores S).1 i ≤ 1 * (↑(1:ℕ):ℝ) / n) ∧
      ∀ i, (scores S).2 i ≤ 1 * (↑(1:ℕ):ℝ) / m
    simp [hs,flat]
  change Fixed w j at fixed
  rw [fixed_cost law fixed] at bnd
  refine ⟨j,bnd,(one_success_count hm hmn sol).trans_eq ?_⟩
  calc
    _ = ∑ Ω, w Ω * bitSuccess (n+m-1) j := by
      refine sum_congr rfl fun Ω _ => ?_
      by_cases hw : w Ω = 0
      · simp [hw]
      · rw [fixed Ω hw]
    _ = _ := by rw [← sum_mul, law.2, one_mul]

private theorem sign_count_mono (h : ℕ) : Monotone (bitSuccess h) := by
  intro i j le
  by_cases hi : i = 0
  · rw [bitSuccess,if_pos hi,bitSuccess]
    split <;> positivity
  rw [bitSuccess, bitSuccess, if_neg hi, if_neg (show j ≠ 0 by omega)]
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) le) (by positivity))

private theorem full_count (hm : 0 < m) (hmn : m ≤ n) (hd : 0 ≤ δ) :
    1-δ ≤ bitSuccess (n+m-1) (n+m-1) := by
  rw [bitSuccess,if_neg (show n+m-1 ≠ 0 by omega),div_self (by positivity),min_self]
  exact sub_le_self _ hd

private theorem envelope_count (hm : 0 < m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1)
    (good : 1-δ ≤ bitSuccess (n+m-1) k) :
    EnvelopeFeasible .fixed n m 1 1 δ k := by
  apply Feasible.tight_envelope
  rcases hd.eq_or_lt with rfl|hp
  · have hk : n+m-1 ≤ k := by
      by_contra! lt
      unfold bitSuccess at good
      split at good
      · norm_num at good
      · have h := good.trans (min_le_right _ _)
        rw [sub_zero, one_le_div (by positivity)] at h
        exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) lt).not_ge h
    obtain ⟨j,plan⟩ := one_count_plan .fixed hm hmn (by omega : 0 < n+m-1)
      le_rfl (full_count hm hmn (le_refl 0))
    refine ⟨j,fun z hz => ?_⟩
    obtain ⟨w,hw,allowed,cap,ok⟩ := plan z hz
    exact ⟨w,hw,allowed,cap.trans (by exact_mod_cast hk),ok⟩
  · exact (one_fixed_iff hm hmn (Or.inl rfl) hp hu).mpr ⟨k,le_rfl,good⟩

/-- With a unit envelope factor, the sign-count criterion characterizes
feasibility at every integer budget, including exact recovery. -/
theorem fix_endpoint_iff (hm : 0 < m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    (BlindFeasible .fixed n m 1 1 δ k ↔ 1-δ ≤ bitSuccess (n+m-1) k) ∧
    (EnvelopeFeasible .fixed n m 1 1 δ k ↔ 1-δ ≤ bitSuccess (n+m-1) k) := by
  have low (h : BlindFeasible .fixed n m 1 1 δ k) :
      1-δ ≤ bitSuccess (n+m-1) k := by
    obtain ⟨j,bnd,ok⟩ := blind_count hm hmn h
    exact ok.trans (sign_count_mono _ (Nat.cast_le.mp bnd))
  have link (h : EnvelopeFeasible .fixed n m 1 1 δ k) :
      BlindFeasible .fixed n m 1 1 δ k := h.hidden one_pos hm hmn le_rfl
  have upper := envelope_count (k:=k) hm hmn hd hu
  exact ⟨⟨low,link ∘ upper⟩,⟨low ∘ link,upper⟩⟩

/-- In either experiment the infimum is attained at the first count
meeting the required success probability. -/
theorem fix_endpoint (hm : 0 < m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    ∃ k : ℕ, IsLeast {j | 1-δ ≤ bitSuccess (n+m-1) j} k ∧
      blindBudget .fixed n m 1 1 δ = k ∧ envelopeBudget .fixed n m 1 1 δ = k := by
  have exists_count : ∃ j : ℕ, 1-δ ≤ bitSuccess (n+m-1) j := ⟨_,full_count hm hmn hd⟩
  let j := Nat.find exists_count
  have least : IsLeast {k | 1-δ ≤ bitSuccess (n+m-1) k} j :=
    ⟨Nat.find_spec exists_count,fun _ h => Nat.find_min' exists_count h⟩
  have upper := envelope_count (k:=j) hm hmn hd hu least.1
  have link {x : ℝ} (h : EnvelopeFeasible .fixed n m 1 1 δ x) :
      BlindFeasible .fixed n m 1 1 δ x := h.hidden one_pos hm hmn le_rfl
  have low (x : ℝ) (h : BlindFeasible .fixed n m 1 1 δ x) : (j:ℝ) ≤ x := by
    obtain ⟨k,bnd,ok⟩ := blind_count hm hmn h
    exact (Nat.cast_le.mpr (least.2 ok)).trans bnd
  have blind : IsLeast {x | BlindFeasible .fixed n m 1 1 δ x} (j:ℝ) :=
    ⟨link upper,fun x hx => low x hx⟩
  have envelope : IsLeast {x | EnvelopeFeasible .fixed n m 1 1 δ x} (j:ℝ) :=
    ⟨upper,fun x hx => low x (link hx)⟩
  exact ⟨j,least,blind.csInf_eq,envelope.csInf_eq⟩

/-- At zero required success both experiments may observe the empty mask. -/
theorem fix_error_one (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    blindBudget .fixed n m 1 α 1 = 0 ∧ envelopeBudget .fixed n m 1 α 1 = 0 := by
  let w := point (∅ : Sample n m)
  have law : IsLaw w := point_law _
  have empty : Allowed .fixed 0 w := point_allowed .fixed (hm.trans_le hmn) hm ∅
  have cost0 : cost w ≤ 0 := by simp [w,point_cost]
  have ok (u : Fin n → ℝ) (v : Fin m → ℝ) : EnvelopeSolves 1 1 u v w := by
    apply envelope_nuclear_solves law
    intro X _ _ _
    rw [sub_self]
    exact sum_nonneg fun Ω _ => by split; exact law.1 Ω; exact le_rfl
  have env : EnvelopeFeasible .fixed n m 1 α 1 0 :=
    ⟨0,fun u v _ _ _ => ⟨w,law,empty,cost0,ok u v⟩⟩
  have blind := env.hidden one_pos hm hmn ha
  have nn (v : Weight n m) (hv : IsLaw v) : 0 ≤ cost v :=
    sum_nonneg fun Ω _ => mul_nonneg (hv.1 Ω) (Nat.cast_nonneg _)
  have lb : IsLeast {x | BlindFeasible .fixed n m 1 α 1 x} 0 := by
    refine ⟨blind,?_⟩
    rintro x ⟨_,v,hv,_,hx,_⟩
    exact (nn v hv).trans hx
  have le : IsLeast {x | EnvelopeFeasible .fixed n m 1 α 1 x} 0 :=
    ⟨env,fun _ h => lb.2 (EnvelopeFeasible.hidden h one_pos hm hmn ha)⟩
  exact ⟨lb.csInf_eq,le.csInf_eq⟩

end MatrixCompletion.Nonadaptive
