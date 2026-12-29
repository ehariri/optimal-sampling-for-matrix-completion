import MatrixCompletion.NAEnvelope

/-! # Rank-one grids on arbitrary supports with strict leverage slack

Distinct integer levels perturb the nonzero factors slightly. On active
entries, equality of two observations reduces to equality of the sums of
the corresponding integer levels.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m L : ℕ} {α : ℝ}

/-- A finite grid of rank-one products indexed by separate row and column levels. -/
def fixMatrix (S : Finset (Fin n)) (T : Finset (Fin m)) (ε : ℝ)
    (x : Fin n → Fin L) (y : Fin m → Fin L) : Mat n m :=
  fun i j => if i ∈ S ∧ j ∈ T then
    Real.exp (ε * ((x i).val + (y j).val : ℕ) / L) else 0

theorem fixMatrix_eq_iff (S : Finset (Fin n)) (T : Finset (Fin m)) {ε : ℝ} (he : 0 < ε)
    {x x' : Fin n → Fin L} {y y' : Fin m → Fin L} {i : Fin n} {j : Fin m}
    (hi : i ∈ S) (hj : j ∈ T) :
    fixMatrix S T ε x y i j = fixMatrix S T ε x' y' i j ↔
      (x i).val + (y j).val = (x' i).val + (y' j).val := by
  have hl : 0 < L := (x i).pos
  have pl : (0:ℝ) < L := by exact_mod_cast hl
  simp only [fixMatrix, hi, hj, and_self, if_true, Real.exp_eq_exp,
    div_left_inj' pl.ne', mul_right_inj' he.ne', Nat.cast_inj]

private def fixAmplitude (S : Finset (Fin n)) (ε : ℝ) (x : Fin n → Fin L)
    (i : Fin n) : ℝ :=
  if i ∈ S then Real.exp (ε * (x i).val / L) else 0

private theorem fix_factor (S : Finset (Fin n)) (hS : S.Nonempty)
    {ε : ℝ} (he : 0 < ε) (hb : Real.exp (2*ε) ≤ α*S.card/n)
    (x : Fin n → Fin L) :
    ∃ (U : Mat n 1) (a : ℝ), 0 < a ∧ U.transpose * U = 1 ∧
      (∀ i, (U i 0)^2 ≤ α/n) ∧ (∀ i, U i 0 * a = fixAmplitude S ε x i) := by
  let f := fixAmplitude S ε x
  let q := ∑ i, (f i)^2
  have sp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have np : (0:ℝ) < n := by
    obtain ⟨i,_⟩ := hS
    exact_mod_cast i.pos
  have low : (S.card:ℝ) ≤ q := by
    calc
      (S.card:ℝ) = ∑ _i ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ S, (f i)^2 := by
        refine sum_le_sum fun i hi => ?_
        simp only [f, fixAmplitude, hi, if_true, pow_two, ← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by positivity)
      _ ≤ q := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have high (i) : (f i)^2 ≤ Real.exp (2*ε) := by
    by_cases hi : i ∈ S
    · simp only [f, fixAmplitude, hi, if_true, pow_two, ← Real.exp_add]
      have lp : (0:ℝ) < L := by exact_mod_cast (x i).pos
      have le : ((x i).val:ℝ) ≤ L := by exact_mod_cast (x i).isLt.le
      apply Real.exp_le_exp.mpr
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ lp).mpr (mul_le_mul_of_nonneg_left le he.le)) (by norm_num)
    · simp [f, fixAmplitude, hi, (Real.exp_pos _).le]
  have qp := sp.trans_le low
  let U : Mat n 1 := fun i _ => f i / √q
  refine ⟨U, √q, Real.sqrt_pos.mpr qp, ?_, ?_, ?_⟩
  · ext k l
    have one : k = l := Subsingleton.elim _ _
    subst l
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, div_pow,
      Real.sq_sqrt qp.le, ← sum_div, Matrix.one_apply_eq]
    exact div_self qp.ne'
  · intro i
    simp only [U, div_pow, Real.sq_sqrt qp.le]
    calc
      (f i)^2 / q ≤ (f i)^2 / S.card :=
        div_le_div_of_nonneg_left (sq_nonneg _) sp low
      _ ≤ (α*S.card/n) / S.card :=
        div_le_div_of_nonneg_right ((high i).trans hb) sp.le
      _ = α/n := by field_simp
  · intro i
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr qp).ne'

/-- Positive slack in both leverage inequalities permits arbitrary finite
levels on either side, at a common scale independent of the grid size. -/
theorem fix_family (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hs : (n:ℝ) < α*S.card) (ht : (m:ℝ) < α*T.card) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : ℕ} (x : Fin n → Fin L) (y : Fin m → Fin L),
      ∃ D : CompactSVD (fixMatrix S T ε x y) 1, Incoherent D α := by
  have np : (0:ℝ) < n := by
    obtain ⟨i,_⟩ := hS
    exact_mod_cast i.pos
  have mp : (0:ℝ) < m := by
    obtain ⟨j,_⟩ := hT
    exact_mod_cast j.pos
  let c : ℝ := min (α*S.card/n) (α*T.card/m)
  have one : 1 < c := lt_min ((one_lt_div np).mpr hs) ((one_lt_div mp).mpr ht)
  let ε := Real.log c / 2
  have he : 0 < ε := half_pos (Real.log_pos one)
  have hc : Real.exp (2*ε) = c := by
    rw [show 2*ε = Real.log c by unfold ε; ring, Real.exp_log (zero_lt_one.trans one)]
  refine ⟨ε, he, ?_⟩
  intro L x y
  obtain ⟨U,a,ha,hu,lu,eu⟩ := fix_factor S hS he (hc.le.trans (min_le_left _ _)) x
  obtain ⟨V,b,hb,hv,lv,ev⟩ := fix_factor T hT he (hc.le.trans (min_le_right _ _)) y
  have recn : fixMatrix S T ε x y =
      U * Matrix.diagonal (fun _ : Fin 1 => a*b) * V.transpose := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_one, if_true]
    rw [show U i 0 * (a*b) * V j 0 = (U i 0 * a) * (V j 0 * b) by ring, eu, ev]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ T
      · simp only [fixMatrix, fixAmplitude, hi, hj, and_self, if_true, Nat.cast_add,
          mul_add, add_div, Real.exp_add]
      · simp [fixMatrix, fixAmplitude, hj]
    · simp [fixMatrix, fixAmplitude, hi]
  let D : CompactSVD (fixMatrix S T ε x y) 1 :=
    ⟨U, V, fun _ => a*b, hu, hv, fun _ => mul_pos ha hb, recn⟩
  refine ⟨D, ?_⟩
  simp only [Incoherent, D, Fin.sum_univ_one, Nat.cast_one, mul_one]
  exact ⟨lu,lv⟩

end
end MatrixCompletion.Nonadaptive
