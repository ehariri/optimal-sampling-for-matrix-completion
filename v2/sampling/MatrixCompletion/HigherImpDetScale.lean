import MatrixCompletion.HigherImpDetFrame

/-! # Varying the length of the isolated row under strict leverage slack -/
namespace MatrixCompletion.Nonadaptive.HigherImpDet
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {μ t : ℝ}

/-- Only one row changes, so the perturbation preserves orthogonality of
the columns whenever that row has at most one nonzero coordinate. -/
def scaled (U : Mat n r) (i : Fin n) (t : ℝ) : Mat n r :=
  fun x l => (if x = i then t else 1) * U x l

private theorem scaled_gram (U : Mat n r) (i : Fin n) (t : ℝ)
    (gram : U.transpose * U = 1) (j l : Fin r) :
    ((scaled U i t).transpose * scaled U i t) j l =
      (1 : Mat r r) j l + (t^2-1) * U i j * U i l := by
  have pair (x : Fin n) :
      scaled U i t x j * scaled U i t x l =
      U x j * U x l + if x = i then (t^2-1) * U i j * U i l else 0 := by
    by_cases h : x = i
    · subst x
      simp only [scaled,if_true]
      ring
    simp [scaled,h]
  have eq := congrFun (congrFun gram j) l
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at eq ⊢
  simp only [pair,sum_add_distrib,eq,sum_ite_eq',mem_univ,if_true]

/-- Renormalizing the columns gives a compact SVD explicitly.
The new column lengths are at least one, so no row energy can grow
by more than the square of the scaling factor. -/
private theorem admissible
    (ha : 1 < μ) (U : Mat n r) (V : Mat m r) (i : Fin n) (j : Fin r)
    (gu : U.transpose * U = 1) (gv : V.transpose * V = 1)
    (flat : ∀ x, energy U x = (r:ℝ)/n) (bound : ∀ y, energy V y ≤ μ*r/m)
    (off : ∀ l, l ≠ j → U i l = 0) (ht : t ∈ Set.Icc 1 (Real.sqrt μ)) :
    ∃ S : CompactSVD (scaled U i t * V.transpose) r, Incoherent S μ := by
  have ht1 := ht.1
  have ap := zero_lt_one.trans ha
  have tp := zero_lt_one.trans_le ht1
  have sq : 1 ≤ t^2 := one_le_pow₀ ht1
  have cap : t^2 ≤ μ := (pow_le_pow_left₀ tp.le ht.2 2).trans_eq (Real.sq_sqrt ap.le)
  let σ (l) := Real.sqrt (1+(t^2-1)*U i l*U i l)
  have one (l) : 1 ≤ σ l := by
    have nn : 0 ≤ (t^2-1)*U i l*U i l := by
      rw [mul_assoc]
      exact mul_nonneg (sub_nonneg.mpr sq) (mul_self_nonneg _)
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right nn)
  have pos (l) := zero_lt_one.trans_le (one l)
  let W : Mat n r := fun x l => scaled U i t x l / σ l
  have gram : W.transpose * W = 1 := by
    ext k l
    have eq : (W.transpose * W) k l =
        ((scaled U i t).transpose * scaled U i t) k l / (σ k * σ l) := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,W,div_mul_div_comm,sum_div]
    rw [eq,scaled_gram U i t gu]
    by_cases h : k = l
    · subst l
      rw [Matrix.one_apply_eq,div_eq_iff (mul_pos (pos k) (pos k)).ne',one_mul,← pow_two]
      have base : 0 ≤ 1 + (t^2-1) * U i k * U i k := by
        rw [mul_assoc]
        exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr sq) (mul_self_nonneg _))
      exact (Real.sq_sqrt base).symm
    · rw [Matrix.one_apply_ne h]
      by_cases hkj : k = j
      · simp [off l (by rintro rfl; contradiction)]
      simp [off k hkj]
  have recon : scaled U i t * V.transpose = W * Matrix.diagonal σ * V.transpose := by
    congr 1
    ext x l
    rw [Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (pos l).ne').symm
  let S : CompactSVD (scaled U i t * V.transpose) r := ⟨W,V,σ,gram,gv,pos,recon⟩
  refine ⟨S,?_,?_⟩
  · intro x
    change ∑ l, (W x l)^2 ≤ _
    calc
      _ ≤ ∑ l, μ * (U x l)^2 := by
        refine sum_le_sum fun l _ => ?_
        dsimp only [W,scaled]
        rw [div_pow,mul_pow]
        refine (div_le_self (by positivity) (one_le_pow₀ (one l))).trans ?_
        exact mul_le_mul_of_nonneg_right (by split; exact cap; simpa using ha.le)
          (sq_nonneg _)
      _ = μ * r / n := by rw [← mul_sum,← energy,flat,← mul_div_assoc]
  · intro y
    exact bound y

/-- All scale factors between one and √μ are admissible and indistinguishable. -/
theorem family (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < μ)
    (Ω : Sample n m) (small : Ω.card < n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) :
    ∃ F : ℝ → Mat n m, Function.Injective F ∧
      (∀ t ∈ Set.Icc 1 (Real.sqrt μ), ∃ S : CompactSVD (F t) r, Incoherent S μ) ∧
      ∀ s t, sampleProj Ω (F s) = sampleProj Ω (F t) := by
  obtain ⟨i,j,V,gv,bound,miss⟩ := isolate hr hrm ha.le Ω small
  have rp : 0 < r := by omega
  have hn := rp.trans_le (hrm.trans hmn)
  obtain ⟨U,gu,flat,off⟩ := aligned rp (hrm.trans hmn) i j
  let F (t : ℝ) := scaled U i t * V.transpose
  refine ⟨F,?_, fun t ht => admissible ha U V i j gu gv flat bound off ht, ?_⟩
  · intro s t he
    have nz : U i j ≠ 0 := by
      intro h
      have z (l) : U i l = 0 := by
        by_cases e : l = j
        · exact e.symm ▸ h
        exact off l e
      have zero : energy U i = 0 := by simp [energy,z]
      rw [flat] at zero
      exact (by positivity : 0 < (r:ℝ)/n).ne' zero
    have eq := congrArg (fun M : Mat n m => M * V) he
    simp only [F,Matrix.mul_assoc,gv,Matrix.mul_one] at eq
    have entry := congrFun (congrFun eq i) j
    simp only [scaled,if_true] at entry
    exact mul_right_cancel₀ nz entry
  · intro s t
    ext x y
    by_cases xy : (x,y) ∈ Ω
    · simp only [sampleProj, if_pos xy,F,Matrix.mul_apply,Matrix.transpose_apply]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : x = i
      · subst x
        by_cases e : l = j
        · subst l
          simp [miss y xy]
        simp [scaled,off l e]
      simp [scaled,h]
    simp [sampleProj,xy]

end
end MatrixCompletion.Nonadaptive.HigherImpDet
