import MatrixCompletion.NARows
import MatrixCompletion.LevLower

/-! # Confidence lower bound from a single missed set of positions

A flat family hides one bit on a set of one-draw probability at most
min(1/2, 4/(rn)). A full row suffices when the dimensions are small.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r k : ℕ} {δ : ℝ}

private theorem light_set (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hn : 1 < n) (p : Law n m) :
    ∃ F : PairedInputs n m,
      (∀ b, ∃ S : CompactSVD (F.matrix b) r, scores S = flat n m r ∧ ∀ j, S.σ j = 1) ∧
      ∃ i, (∑ e ∈ F.cells i, p.prob e) ≤ 1/2 ∧
        (∑ e ∈ F.cells i, p.prob e) ≤ 4 / ↑(r*n) := by
  have hrn := hrm.trans hmn
  have hn' := hr.trans_le hrn
  haveI : NeZero n := ⟨hn'.ne'⟩
  have pr : (0:ℝ) < ↑(r*n) := by positivity
  by_cases big : 8 ≤ r*n
  · obtain ⟨G⟩ := rectangular_family hr hrn hrm (le_refl (1:ℝ))
    obtain ⟨F,hF⟩ := permute_family hr hrn hrm G p.prob p.mass
    refine ⟨F.toPairedInputs,?_,?_⟩
    · intro b
      obtain ⟨S,inc,one⟩ := F.admissible b
      exact ⟨S,scores_flat S hn' (hr.trans_le hrm) inc,one⟩
    · have pos : 0 < F.k := by have := F.many; omega
      haveI : NeZero F.k := ⟨pos.ne'⟩
      have total : (∑ i, ∑ e ∈ F.cells i, p.prob e) ≤ ∑ _ : Fin F.k, (4:ℝ) / ↑(r*n) := by
        simpa [max_eq_left hmn] using hF
      obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty total
      refine ⟨i,hi.trans ((div_le_iff₀ pr).mpr ?_),hi⟩
      linarith only [show (8:ℝ) ≤ ↑(r*n) by exact_mod_cast big]
  obtain ⟨F,⟨e,he⟩,good⟩ := row_family hr hrn hrm
  let row (i : Fin n) := ∑ j : Fin m, p.prob (i,j)
  have total : ∑ i, row i ≤ ∑ _ : Fin n, (1:ℝ)/n := by
    have sum : ∑ i, row i = 1 := by simpa only [row,Fintype.sum_prod_type,Entry] using p.mass
    rw [sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨F,good,e.symm i,?_⟩
  rw [he,e.apply_symm_apply,sum_product,sum_singleton]
  have npos : (0:ℝ) < n := by positivity
  constructor
  · exact hi.trans ((div_le_iff₀ npos).mpr (by
      linarith only [show (2:ℝ) ≤ n by exact_mod_cast hn]))
  · refine hi.trans ((div_le_div_iff₀ npos pr).mpr ?_)
    have bound : r*n ≤ 4*n := by omega
    rw [one_mul]
    exact_mod_cast bound

private theorem miss_cost {q R : ℝ} (hp : 0 < δ) (hd : δ ≤ 1/10)
    (hR : 0 < R) (nn : 0 ≤ q) (half : q ≤ 1/2) (light : q ≤ 4/R)
    (small : (k:ℝ) ≤ R*(-Real.log δ)/16) :
    2 * δ < (1-q)^k := by
  have pq : 0 < 1-q := by linarith
  have lg : -(2*q) ≤ Real.log (1-q) := by
    have inv : (1-q)⁻¹ ≤ 1+2*q := (inv_le_iff_one_le_mul₀ pq).mpr
      (by nlinarith only [mul_nonneg nn (show 0 ≤ 1-2*q by linarith only [half])])
    linarith only [inv, Real.one_sub_inv_le_log_of_pos pq]
  have cost := mul_le_mul small light nn ((Nat.cast_nonneg k).trans small)
  rw [show R*(-Real.log δ)/16*(4/R) = -Real.log δ/4 by field_simp; ring] at cost
  have lt := Real.log_lt_log (show 0 < δ * 2^2 by positivity)
    (show δ * 2^2 < 1 by linarith only [hd])
  rw [Real.log_mul hp.ne' (by norm_num),Real.log_pow,Real.log_one] at lt
  rw [← Real.log_lt_log_iff (by positivity) (pow_pos pq k),Real.log_pow,
    Real.log_mul (by norm_num) hp.ne']
  norm_num at lt
  linarith only [lt,cost,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg k)]

/-- Any score-only iid plan fails on some flat input whenever the budget
is too small for even one designated set to be hit reliably. -/
theorem iid_one_miss (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (small : (k:ℝ) ≤ ↑(r*n)*(-Real.log δ)/16)
    (P : Plan n m) (A : Leverage.Decoder n m k) :
    ∃ X : Mat n m, ∃ S : CompactSVD X r, scores S = flat n m r ∧
      (∀ j, S.σ j = 1) ∧ δ < error P A S := by
  let p := P (flat n m r)
  obtain ⟨F,good,i,half,light⟩ := light_set hr hrm hmn hn p
  let w (x : Fin k → Entry n m) := ∏ t, p.prob (x t)
  have nn (x) : 0 ≤ w x := prod_nonneg fun _ _ => p.nonneg _
  have total : ∑ x, w x = 1 := iid_total k p.prob p.mass
  let hit := ∑ x : Fin k → Entry n m, if hitsAll F.cells (univ.image x) then w x else 0
  have cover : hit + (1 - ∑ e ∈ F.cells i, p.prob e)^k ≤ 1 := by
    unfold hit
    rw [← iid_miss k p.prob p.mass, ← sum_add_distrib]
    refine le_trans ?_ total.le
    refine sum_le_sum fun x _ => ?_
    by_cases h : hitsAll F.cells (univ.image x)
    · rw [if_pos h, if_neg (show ¬ Disjoint (univ.image x) (F.cells i) from fun a => h ⟨i,a⟩),
        add_zero]
    rw [if_neg h, zero_add]
    split
    · exact le_rfl
    exact nn x
  have small_miss := miss_cost hp hd (by positivity : (0:ℝ) < ↑(r*n))
    (sum_nonneg fun e _ => p.nonneg e) half light small
  obtain ⟨b,bad⟩ := rect_records F (univ : Finset (Fin k → Entry n m))
    (fun x => univ.image x) w (fun x _ => nn x) total hit rfl (A (flat n m r))
  obtain ⟨S,eq,one⟩ := good b
  refine ⟨_,S,eq,one,?_⟩
  rw [error,eq]
  exact lt_of_lt_of_le (by linarith only [cover,small_miss]) bad

end
end MatrixCompletion.Nonadaptive
