import Fast.NumericsProcedure
import Fast.ComparisonScales

/-!
# Primitive loops for the finite computation

These identities identify the sparse and factorized operands, power
recurrence, scalar loop and integer stopping rules used in the operation
count. No logarithm, factorial, exponential or general matrix power has
to be evaluated as a single primitive.
-/

open Fast.Recovery Fast.Numerics Fast.Gevrey ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Runtime

variable {n r m b c : ℕ} {p ε : ℝ}

/-- The state always admits the two thin factors with at most r columns.
The middle factor can be absorbed in the first one before computing
observed entries. -/
theorem thin_state (s : State n r) :
    ∃ L : Block n s.l, action s.X = L.comp (s.W†) ∧ s.l ≤ r := by
  refine ⟨(action s.X).comp s.W, ?_, s.width⟩
  have h := s.support
  rw [off, comp_sub, comp_id, onto, ← comp_assoc] at h
  exact sub_eq_zero.mp h

theorem factor_entry {X : Mat n} {L R : Block n b}
    (h : action X = L.comp (R†)) (i j : Fin n) :
    X (i,j) = ∑ k, (L†) (EuclideanSpace.single i 1) k *
      (R†) (EuclideanSpace.single j 1) k := by
  have hx : X (i,j) = ⟪EuclideanSpace.single i (1 : ℝ),
      action X (EuclideanSpace.single j 1)⟫ := by
    rw [action_col, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [hx, h, comp_apply, ← adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The residual is supported exactly where previously read entries
are available. All other locations are implicit zeros. -/
def residual (Ω : Finset (Entry n)) (p : ℝ) (M X : Mat n) :=
  (1 / p) • (observe Ω M - observe Ω X)

theorem residual_entry (Ω : Finset (Entry n)) (p : ℝ) (M X : Mat n) (i : Entry n) :
    residual Ω p M X i = if i ∈ Ω then (M i - X i) / p else 0 := by
  by_cases hi : i ∈ Ω <;> simp [residual, observe, hi, div_eq_mul_inv, mul_comm]

theorem sparse_correction (Ω : Finset (Entry n)) (p : ℝ) (M : Mat n)
    {X : Mat n} {L R : Block n r} (h : action X = L.comp (R†)) (Z : Block n b) :
    (action (correction Ω p (observe Ω M) X)).comp Z =
      L.comp ((R†).comp Z) + (action (residual Ω p M X)).comp Z ∧
    ((action (correction Ω p (observe Ω M) X))†).comp Z =
      R.comp ((L†).comp Z) + ((action (residual Ω p M X))†).comp Z := by
  have he : action (correction Ω p (observe Ω M) X) =
      L.comp (R†) + action (residual Ω p M X) := by
    rw [← h, ← sub_eq_iff_eq_add, ← action_sub]
    exact congrArg action (add_sub_cancel_right X (residual Ω p M X))
  rw [he, add_comp, comp_assoc, map_add, adjoint_comp, adjoint_adjoint, add_comp, comp_assoc]
  exact ⟨rfl,rfl⟩

/-- Feed each successive multiplication only the most recent block.
Count each application of Y or its transpose. -/
def powerLoop (Y : Sq n) (Z : Block n b) : ℕ → Block n b × ℕ
  | 0 => (Y.comp Z, 1)
  | t+1 =>
    let prev := powerLoop Y Z t
    (Y.comp ((Y†).comp prev.1), prev.2 + 2)

theorem powerLoop_spec (Y : Sq n) (Z : Block n b) (t : ℕ) :
    powerLoop Y Z t = ((Power.sketch Y (Y†) t).comp Z, 2*t+1) := by
  induction t with
  | zero => simp [powerLoop]
  | succ t ih =>
    rw [powerLoop, ih, Power.sketch_succ, comp_assoc, comp_assoc]
    exact Prod.ext rfl (by dsimp; omega)

theorem sketch_count (Y : Sq n) (Z : Block n b) (c : ℕ) :
    powerLoop Y Z (100*c) = (powered Y c Z, 2*(100*c)+1) :=
  powerLoop_spec Y Z _

/-- Accumulate Taylor coefficients by maintaining the current term.
The loop index is the number of completed updates. -/
def polyLoop (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t+1 =>
    let prev := polyLoop x t
    let term := prev.1 * (-x) / (t+1 : ℕ)
    (term, prev.2 + term)

theorem polyLoop_spec (x : ℝ) (t : ℕ) :
    polyLoop x t = ((-x)^t / (t.factorial : ℝ), expPoly (t+1) x) := by
  induction t with
  | zero => simp [polyLoop,expPoly]
  | succ t ih =>
    have ht : ((-x)^t / (t.factorial : ℝ)) * (-x) / (t+1 : ℕ) =
        (-x)^(t+1) / ((t+1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [polyLoop, ih]
    dsimp only
    rw [ht, expPoly, expPoly, Finset.sum_range_succ _ (t+1)]

theorem exp_loop (c : ℕ) (x : ℝ) :
    approxExp c x = if 200*(c:ℝ) < x then 0 else (polyLoop x (4000*c)).2 := by
  rw [polyLoop_spec, approxExp]

/-- Use exactly two bump values. Share the numerator with the sum
in the denominator. -/
theorem scalar_loop (c : ℕ) (z : ℝ) :
    approxCore c z =
      let s := coreArg z
      let u := approxB c (2*s)
      let v := approxB c (2-2*s)
      (1-u/(u+v))*coreScale z := rfl


/-- Stopping counts from successive doublings. -/
def rounds (n : ℕ) : ℕ := ⌈Real.log n / Real.log 2⌉₊

theorem ceiling_doubling {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ⌈Real.log x / Real.log 2⌉₊ ≤ k ↔ x ≤ (2:ℝ)^k := by
  rw [Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num)),
    ← Real.log_pow, Real.log_le_log_iff hx (by positivity)]

theorem rounds_spec (hn : 1 ≤ n) (k : ℕ) : rounds n ≤ k ↔ n ≤ 2^k := by
  unfold rounds
  rw [ceiling_doubling (by positivity)]
  norm_cast

theorem rounds_cover (hn : 1 ≤ n) : n ≤ 2^rounds n :=
  (rounds_spec hn _).mp le_rfl

theorem rounds_pos (hn : 2 ≤ n) : 1 ≤ rounds n := by
  by_contra! h
  have h' := rounds_cover (show 1 ≤ n by omega)
  rw [show rounds n = 0 by omega, pow_zero] at h'
  omega

theorem stop_spec (hr : 1 ≤ r) (he : 0 < ε) (k : ℕ) :
    iterations r ε ≤ k ↔ 24*Real.sqrt r / ε ≤ (2:ℝ)^k :=
  ceiling_doubling (by positivity) _

theorem doubling_count (hn : 2 ≤ n) : Comparison.doublings n ≤ 3*rounds n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt n ≤ (n:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith only [hn']⟩
  have hpow : (n:ℝ) ≤ (2:ℝ)^rounds n := by
    exact_mod_cast rounds_cover (show 1 ≤ n by omega)
  apply (ceiling_doubling (by positivity : 0 < 2*n*Real.sqrt n) _).mpr
  rw [mul_comm 3, pow_mul, pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hn'.trans hpow) hpow (by positivity) (by positivity))
    (hs.trans hpow) (Real.sqrt_nonneg _) (by positivity)

variable [NeZero n]

/-- The actual initialization loop stops at the first doubled peak
that covers twice the scaled observation norm. -/
theorem initial_loop (hn : 2 ≤ n) (hp : 0 < p) (hinv : 1/p ≤ n)
    (B : Mat n) (he : 0 < peak B) :
    ∃ k ≤ 3*rounds n, initial p B = peak B * 2^k ∧
      2*(‖B‖/Real.sqrt p) ≤ peak B * 2^k ∧
      ∀ j < k, peak B * 2^j < 2*(‖B‖/Real.sqrt p) := by
  have h := Comparison.doubling_budget hp hinv B he.le
  have hex : ∃ j : ℕ, 2*(‖B‖/Real.sqrt p) ≤ peak B * 2^j := ⟨_,h⟩
  refine ⟨Nat.find hex, (Nat.find_min' _ h).trans (doubling_count hn), ?_, Nat.find_spec hex,
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩
  unfold initial
  rw [dif_pos he]

end Fast.Runtime

