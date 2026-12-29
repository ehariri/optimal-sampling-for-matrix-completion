import MatrixCompletion.BorPatchBase

/-! # Removing redundant score coordinates

A square orthogonal factor contributes no constraints. On either remaining
side, the sum of all row scores is the rank, so one coordinate is redundant.
-/

namespace MatrixCompletion.Nonadaptive.BorPatch
noncomputable section
open Finset Classical Matrix Leverage

variable {n m r d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def count (n r : ℕ) : ℕ := if n = r then 0 else n-1

theorem count_le : count n r ≤ n := by unfold count; split <;> omega

def trim (r : ℕ) (u : Fin n → ℝ) : Fin (count n r) → ℝ :=
  fun i => u (Fin.castLE count_le i)

theorem trim_inj {A B : Mat n r} (a : A.transpose * A = 1) (b : B.transpose * B = 1)
    (e : trim r (lev A) = trim r (lev B)) : lev A = lev B := by
  by_cases sq : n = r
  · subst n
    have one (U : Mat r r) (hu : U.transpose * U = 1) (i : Fin r) : lev U i = 1 := by
      have h : U * U.transpose = 1 := Matrix.mul_eq_one_comm.mp hu
      simpa only [lev, Matrix.mul_apply, Matrix.transpose_apply, pow_two, Matrix.one_apply_eq]
        using congrFun (congrFun h i) i
    exact funext fun i => (one A a i).trans (one B b i).symm
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k =>
    have h (i : Fin k) : lev A i.castSucc = lev B i.castSucc :=
      congrFun e ⟨i.val,by simpa only [count,if_neg sq,Nat.add_sub_cancel] using i.isLt⟩
    have last := (sum_lev A a).trans (sum_lev B b).symm
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at last
    simp only [h] at last
    exact funext (Fin.lastCases (add_left_cancel last) h)

def prDiag (Z : Mat n r) (i : Fin n) : ℝ :=
  (Z * (Z.transpose * Z)⁻¹ * Z.transpose) i i

theorem trim_smooth {U : Set E} {Z : E → Mat n r}
    (hZ : Smooth U Z) (hu : ∀ x ∈ U, IsUnit ((Z x).transpose * Z x)) :
    ContDiffOn ℝ 1 (fun x => trim r (prDiag (Z x))) U := by
  have hp := (hZ.mul (hZ.gram.inv hu)).mul hZ.transpose
  exact contDiffOn_pi.mpr fun i => hp (Fin.castLE count_le i) (Fin.castLE count_le i)

def cut (r : ℕ) (z : Scores n m) : Scores (count n r) (count m r) :=
  (trim r z.1, trim r z.2)

theorem cut_inj {X Y : Mat n m} (S : CompactSVD X r) (T : CompactSVD Y r)
    (e : cut r (scores S) = cut r (scores T)) : scores S = scores T :=
  Prod.ext (trim_inj S.orthU T.orthU (congrArg Prod.fst e))
    (trim_inj S.orthV T.orthV (congrArg Prod.snd e))


variable (hn : r ≤ n) (hm : r ≤ m)

def shortScores (a : Param n m r) : Scores (count n r) (count m r) :=
  cut r (prDiag (leftGraph hn a), prDiag (rightGraph hm a))

theorem short_smooth : ContDiffOn ℝ 1 (shortScores hn hm) (domain hn hm) :=
  (trim_smooth (left_smooth hn) (U := domain hn hm) (fun _ ha => ha.1.1)).prodMk
    (trim_smooth (right_smooth hm) (fun _ ha => ha.1.2))

theorem short_svd {a : Param n m r} (ha : a ∈ domain hn hm) :
    ∃ S : CompactSVD (point hn hm a) r, cut r (scores S) = shortScores hn hm a := by
  obtain ⟨S,e⟩ := chart_svd (leftGraph hn a) (rightGraph hm a) (core a)
    ha.1.1 ha.1.2 ha.2
  exact ⟨S,congrArg (cut r) e⟩

include hn in
theorem side_count (hr : 0 < r) : (r-1)*(n-r-1) + count n r = (n-r)*r := by
  unfold count
  split
  · subst n
    simp
  · have h1 : n-r = n-r-1+1 := by omega
    have h2 : n-1 = n-r-1+(r-1)+1 := by omega
    have h3 : r = r-1+1 := by omega
    nlinarith [congrArg (fun t => t*r) h1,congrArg (fun t => t*(n-r-1)) h3]

include hn hm in
theorem room (hr : 0 < r) (hd : d ≤ r*r + (r-1)*((n-r-1)+(m-r-1))) :
    d + Module.finrank ℝ (Scores (count n r) (count m r)) ≤
      Module.finrank ℝ (Param n m r) := by
  simp only [Scores, Param, Raw, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Nat.mul_add] at hd
  have l := side_count hn hr
  have u := side_count hm hr
  omega

end
end MatrixCompletion.Nonadaptive.BorPatch

