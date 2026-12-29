import MatrixCompletion.Foundations

/-! # Sizes of hidden supports and cancellation of the pair counts -/

namespace MatrixCompletion.Nonadaptive

/-- The chosen support has at least two points and strict leverage slack. -/
theorem fix_support_size {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (ha : 1 < α) :
    let a := max 2 (⌊(n:ℝ)/α⌋₊+1)
    2 ≤ a ∧ a ≤ n ∧ (n:ℝ) < α*a := by
  have hp : 0 < α := zero_lt_one.trans ha
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : ⌊(n:ℝ)/α⌋₊ < n :=
    (Nat.floor_lt (by positivity)).mpr (div_lt_self np ha)
  refine ⟨le_max_left _ _, max_le hn hlt, ?_⟩
  rw [mul_comm]
  apply (div_lt_iff₀ hp).mp
  rw [Nat.cast_max, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).trans_le (le_max_right _ _)

private theorem fix_line_factor {n a : ℕ} {α : ℝ} (hn : 2 ≤ n) (ha : 1 < α)
    (size : a = max 2 (⌊(n:ℝ)/α⌋₊+1)) :
    ((a:ℝ)*(a-1))/(n*(n-1:ℝ)) * (n * min α (n:ℝ)) ≤ 4 * ((a:ℝ)-1) := by
  have hp : 0 < α := zero_lt_one.trans ha
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have nm : 0 < (n:ℝ)-1 := by linarith
  have a2 : (2:ℝ) ≤ a := by rw [size, Nat.cast_max]; exact_mod_cast le_max_left _ _
  have am : 0 < (a:ℝ)-1 := by linarith
  have bp : 0 < min α (n:ℝ) := by positivity
  have bound : (a:ℝ) * min α (n:ℝ) ≤ 2*n := by
    have one : 1 ≤ (n:ℝ)/min α (n:ℝ) := (one_le_div bp).mpr (min_le_right _ _)
    have frac := div_le_div_of_nonneg_left np.le bp (min_le_left α (n:ℝ))
    have fl := Nat.floor_le (by positivity : 0 ≤ (n:ℝ)/α)
    apply (le_div_iff₀ bp).mp
    rw [size, Nat.cast_max, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc]
    exact max_le (by linarith only [one]) (by linarith only [one, frac, fl])
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = ((a:ℝ) * min α (n:ℝ)) * (n * (a-1:ℝ)) := by ring
    _ ≤ (4 * (n-1:ℝ)) * (n * (a-1:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [bound,n2]) (by positivity)
    _ = _ := by ring

/-- Cancel the positive factors of the support sizes from the averaged
pair inequality to obtain the square-root bound for the fixed budget. -/
theorem fix_cancel {n m k a b : ℕ} {α δ : ℝ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hu : δ ≤ 1)
    (asize : a = max 2 (⌊(n:ℝ)/α⌋₊+1)) (bsize : b = max 2 (⌊(m:ℝ)/α⌋₊+1))
    (avg : (1-δ)*((a:ℝ)-1)*((b:ℝ)-1) ≤ (k:ℝ)^2 *
      (((a:ℝ)*(a-1))/(n*(n-1:ℝ))) * (((b:ℝ)*(b-1))/(m*(m-1:ℝ)))) :
    Real.sqrt ((1-δ)*((m:ℝ)*min α (n:ℝ))*((n:ℝ)*min α (m:ℝ))) ≤ 4*(k:ℝ) := by
  have hn := hm.trans hmn
  have hp : 0 < α := zero_lt_one.trans ha
  have hq := sub_nonneg.mpr hu
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have a2 : (2:ℝ) ≤ a := by rw [asize, Nat.cast_max]; exact_mod_cast le_max_left _ _
  have b2 : (2:ℝ) ≤ b := by rw [bsize, Nat.cast_max]; exact_mod_cast le_max_left _ _
  have ap : 0 < (a:ℝ)-1 := by linarith only [a2]
  have bp : 0 < (b:ℝ)-1 := by linarith only [b2]
  have mp : 0 < (m:ℝ)-1 := by linarith only [m2]
  let A := ((a:ℝ)*(a-1))/(n*(n-1:ℝ))
  let B := ((b:ℝ)*(b-1))/(m*(m-1:ℝ))
  let U := (n:ℝ) * min α (n:ℝ)
  let V := (m:ℝ) * min α (m:ℝ)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos ap bp)
  calc
    _ = ((1-δ)*((a:ℝ)-1)*((b:ℝ)-1)) * (U*V) := by unfold U V; ring
    _ ≤ ((k:ℝ)^2 * A * B) * (U*V) :=
      mul_le_mul_of_nonneg_right avg (by unfold U V; positivity)
    _ = (k:ℝ)^2 * ((A*U)*(B*V)) := by ring
    _ ≤ (k:ℝ)^2 * ((4*(a-1:ℝ))*(4*(b-1:ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (fix_line_factor hn ha asize) (fix_line_factor hm ha bsize)
          (by unfold B V; positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end MatrixCompletion.Nonadaptive
