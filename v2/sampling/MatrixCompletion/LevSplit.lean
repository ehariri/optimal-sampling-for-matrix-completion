import MatrixCompletion.Foundations

/-! # Equalizing leverage by replicating coordinates

Each copy of a coordinate carries its value divided by the square root of
its multiplicity. The replication map is isometric. The recommended counts
keep even coordinates of zero leverage, and at most double the dimension.
-/

namespace MatrixCompletion.Leverage
noncomputable section
open Finset

variable {n r m : ℕ}

/-- The row leverage of a frame with orthonormal columns. -/
def lev (U : Mat n r) (i : Fin n) : ℝ := ∑ j, (U i j)^2

theorem lev_nonneg (U : Mat n r) (i : Fin n) : 0 ≤ lev U i :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem sum_lev (U : Mat n r) (gram : U.transpose * U = 1) :
    ∑ i, lev U i = (r:ℝ) := by
  have one (j : Fin r) : ∑ i, (U i j)^2 = 1 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,pow_two] using congrFun (congrFun gram j) j
  unfold lev
  rw [sum_comm]
  simp [one]

/-- A coordinate of zero leverage also has one representative. -/
def copies (U : Mat n r) (i : Fin n) : ℕ :=
  max 1 ⌈(n:ℝ)*lev U i/r⌉₊

theorem copies_pos (U : Mat n r) (i : Fin n) : 0 < copies U i := by
  unfold copies
  omega

theorem copies_bounds (U : Mat n r) (i : Fin n) :
    (n:ℝ)*lev U i/r ≤ copies U i ∧ (copies U i:ℝ) ≤ (n:ℝ)*lev U i/r + 1 := by
  have h : 0 ≤ (n:ℝ)*lev U i/r := by have := lev_nonneg U i; positivity
  unfold copies
  rw [Nat.cast_max,Nat.cast_one]
  exact ⟨(Nat.le_ceil _).trans (le_max_right _ _),
    max_le (le_add_of_nonneg_left h) (Nat.ceil_lt_add_one h).le⟩

/-- Number of coordinates in the larger space. -/
def total (k : Fin n → ℕ) : ℕ := ∑ i, k i

theorem total_bounds (U : Mat n r) (gram : U.transpose * U = 1) (hr : 0 < r) :
    n ≤ total (copies U) ∧ total (copies U) ≤ 2*n := by
  constructor
  · simpa [total] using sum_le_sum (s := univ) (fun i _ => show 1 ≤ copies U i from copies_pos U i)
  · have h := sum_le_sum (s := univ) (fun i _ => (copies_bounds U i).2)
    rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_lev U gram, mul_div_cancel_right₀ _
      (by positivity : (r:ℝ) ≠ 0), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← two_mul, ← Nat.cast_sum] at h
    unfold total
    exact_mod_cast h

private def copyEquiv (k : Fin n → ℕ) : (Σ i, Fin (k i)) ≃ Fin (total k) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,total])

/-- Map a coordinate in the larger space to its original index.
Only the list of multiplicities enters this map. -/
def idx (k : Fin n → ℕ) (a : Fin (total k)) : Fin n := ((copyEquiv k).symm a).1

theorem idx_card (k : Fin n → ℕ) (i : Fin n) :
    (univ.filter fun a => idx k a = i).card = k i := by
  unfold idx
  rw [card_filter,(copyEquiv k).symm.sum_comp (fun z => if z.1 = i then 1 else 0),
    Fintype.sum_sigma]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ ne
    simp [ne]

theorem sum_idx (k : Fin n → ℕ) (f : Fin n → ℝ) :
    ∑ a, f (idx k a) = ∑ i, k i * f i := by
  unfold idx
  rw [(copyEquiv k).symm.sum_comp (fun z => f z.1), Fintype.sum_sigma]
  simp

/-- Isometric replication, with one nonzero coefficient per copy. -/
def splitMat (k : Fin n → ℕ) : Mat (total k) n :=
  fun a i => if idx k a = i then √(1/(k i:ℝ)) else 0

theorem split_mul (k : Fin n → ℕ) (X : Mat n m) (a : Fin (total k)) (j : Fin m) :
    (splitMat k * X) a j = √(1/(k (idx k a) : ℝ)) * X (idx k a) j := by
  simp [Matrix.mul_apply,splitMat,ite_mul]

theorem split_gram (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    (splitMat k).transpose * splitMat k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, splitMat]
  rw [sum_idx k (fun z => (if z = i then √(1/(k i:ℝ)) else 0) *
    (if z = j then √(1/(k j:ℝ)) else 0))]
  by_cases eq : i = j
  · subst j
    have h : (k i:ℝ) ≠ 0 := by exact_mod_cast (hk i).ne'
    simp [← sq,ite_pow,mul_ite,h]
  · simp [ite_mul,mul_ite,eq,Ne.symm eq]

/-- All leverage scores of the replicated frame are at most twice their mean. -/
theorem split_leverage (U : Mat n r) (gram : U.transpose * U = 1)
    (hr : 0 < r) (hn : 0 < n) (a : Fin (total (copies U))) :
    ∑ j, ((splitMat (copies U) * U) a j)^2 ≤ 2*(r:ℝ)/total (copies U) := by
  let i := idx (copies U) a
  have cp : (0:ℝ) < copies U i := by exact_mod_cast copies_pos U i
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have t := total_bounds U gram hr
  have tp : (0:ℝ) < total (copies U) := by exact_mod_cast hn.trans_le t.1
  simp only [split_mul,mul_pow,← mul_sum]
  change (√(1/(copies U i:ℝ)))^2 * lev U i ≤ _
  rw [Real.sq_sqrt (by positivity),one_div,inv_mul_eq_div]
  calc
    _ ≤ (r:ℝ)/n := by
      apply (div_le_div_iff₀ cp np).mpr
      linarith only [(div_le_iff₀ rp).mp (copies_bounds U i).1]
    _ ≤ _ := by
      apply (div_le_div_iff₀ np tp).mpr
      have tb : (total (copies U):ℝ) ≤ 2*n := by exact_mod_cast t.2
      linarith only [mul_le_mul_of_nonneg_left tb rp.le]

end
end MatrixCompletion.Leverage
