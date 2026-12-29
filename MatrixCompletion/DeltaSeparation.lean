import MatrixCompletion.DeltaClassification
import MatrixCompletion.DeltaFixedRows

/-! # A separation at reciprocal success probability

At rank two and success 1/n, an arbitrary mask costs a constant in
expectation, but fixing its size forces order n observations. -/
namespace MatrixCompletion.Nonadaptive
noncomputable section

variable {n m r : ℕ} {δ ε b : ℝ} {d : Model}

theorem Feasible.relax_error (h : Feasible d n m r δ b) (le : δ ≤ ε) :
    Feasible d n m r ε b := by
  obtain ⟨k, use⟩ := h
  refine ⟨k, fun z hz => ?_⟩
  obtain ⟨w, law, spec, costle, β, inst, f, p, nn, norm, perf, A, ok⟩ := use z hz
  exact ⟨w, law, spec, costle, β, inst, f, p, nn, norm, perf, A,
    fun X S hz => (ok X S hz).trans le⟩

private theorem twice_count {k : ℕ} (hn : 4 ≤ n)
    (h : 1/(n:ℝ) ≤ (2:ℝ)^k / (2:ℝ)^n) : (n:ℝ)/2 ≤ k := by
  have np : 0 < n := by omega
  have grow (j : ℕ) (hj : 4 ≤ j) : (j:ℝ)^2 ≤ (2:ℝ)^j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Nat.cast_succ,pow_succ (2:ℝ) j]
      have four : (4:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith only [ih, four, sq_nonneg ((j:ℝ)-2)]
  have mid : (2:ℝ)^n ≤ (2:ℝ)^k * n := by
    simpa only [one_mul] using (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have top : (2:ℝ)^n ≤ 2^(k+k) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
    rw [← sq,pow_add _ k k, ← sq]
    refine (pow_le_pow_left₀ (by positivity) mid 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (grow n hn) (by positivity)
  have out : n ≤ k+k := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp top
  have hh : (n:ℝ) ≤ (k:ℝ) + k := by exact_mod_cast out
  linarith only [hh]

private theorem rank_two_scale (hm : 2 ≤ m)
    (hd : 1/10 ≤ δ) (hu : δ ≤ 1) :
    (n:ℝ) ≤ jointRate n m 2 δ ∧ jointRate n m 2 δ ≤ 40*(n:ℝ) := by
  have pos : 0 < δ := by linarith
  have hi : (2:ℝ) / δ ≤ 20 := (div_le_iff₀ pos).mpr (by linarith)
  have lo : (2:ℝ) ≤ 2/δ := (le_div_iff₀ pos).mpr (by linarith)
  have upper := Real.log_le_sub_one_of_pos (by positivity : 0 < 2/δ)
  have lower := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)).trans
    (Real.log_le_log (by norm_num) lo)
  have np : (0:ℝ) ≤ n := by positivity
  unfold jointRate
  norm_num only [Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · refine le_min ?_ ?_
    · exact_mod_cast (Nat.le_mul_of_pos_right n (by omega : 0 < m))
    · nlinarith only [mul_le_mul_of_nonneg_left lower np]
  · refine (min_le_right _ _).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (upper.trans (show 2/δ-1 ≤ 20 by linarith)) np]

/-- Matching constant and linear costs at success 1/n, with no aspect
ratio restriction. This compares two uses of the same randomized masks. -/
theorem reciprocal_separation (hm : 2 ≤ m) (hmn : m ≤ n) (hn : 4 ≤ n) :
    let err := 1-1/(n:ℝ)
    1/2^50 ≤ budget .joint n m 2 err ∧ budget .joint n m 2 err ≤ 2^61 ∧
    (n:ℝ)/2 ≤ budget .fixed n m 2 err ∧ budget .fixed n m 2 err ≤ 2^56 * n := by
  intro err
  have four : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have hd : 1/10 ≤ err := by
    unfold err
    have ub : 1/(n:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) four
    linarith only [ub]
  have hp : 0 < err := by linarith
  have hu : err < 1 := sub_lt_self _ (by positivity)
  have eq : 1-err = 1/(n:ℝ) := by unfold err; ring
  obtain ⟨lo,up⟩ := joint_all_delta le_rfl hm hmn hp hu
  rw [eq] at lo up
  obtain ⟨a,b⟩ := rank_two_scale (n:=n) hm hd hu.le
  have paid : 1/(n:ℝ) * n = 1 := one_div_mul_cancel np.ne'
  have fixedlo (x) (hx : Feasible .fixed n m 2 err x) : (n:ℝ)/2 ≤ x := by
    obtain ⟨k,bound,suc⟩ := fixed_rows_all (by decide) hm hmn (.inl rfl) hx
    rw [eq] at suc
    exact (twice_count hn suc).trans bound
  obtain ⟨x,hx,cap⟩ := mask_upper .fixed (by decide) hm hmn
    (by norm_num : (0:ℝ)<1/10) le_rfl
  change x ≤ 2^50 * jointRate n m 2 (1/10) at cap
  have cap' := (rank_two_scale (n:=n) hm (δ:=1/10) le_rfl (by norm_num)).2
  have feas := hx.relax_error hd
  refine ⟨le_trans ?_ lo, up.trans ?_, le_csInf ⟨x,feas⟩ fixedlo,
    (csInf_le ⟨_,fixedlo⟩ feas).trans ?_⟩
  · linarith only [paid,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1/(n:ℝ))]
  · linarith only [paid,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1/(n:ℝ))]
  · linarith only [cap,cap',np]

end
end MatrixCompletion.Nonadaptive
