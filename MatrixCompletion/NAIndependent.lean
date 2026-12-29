import MatrixCompletion.NAIndependentTail
import MatrixCompletion.NAIndependentVariance
import MatrixCompletion.NABernoulli
import MatrixCompletion.NAGeometry
import MatrixCompletion.NAPermutation

/-! # Independent masks must pay the dimension logarithm

Average over column permutations and apply Jensen's inequality jointly over
the realized mask and the index of a rectangle. The selected permutation is
fixed before sampling. Disjoint rectangles have independent miss events.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Minimax Classical

variable {n m r : ℕ} {w : Weight n m} {δ b : ℝ}

private theorem average_power {k l : ℕ} {z : ℝ}
    (hw : IsLaw w) (hk : 0 < (k:ℝ)) (hz : 0 ≤ z)
    (f : Sample n m → Fin k → ℝ) (pos : ∀ Ω i, 0 ≤ f Ω i)
    (mean : (k:ℝ)*z ≤ ∑ Ω, w Ω * ∑ i, f Ω i) :
    (k:ℝ)*z^l ≤ ∑ Ω, w Ω * ∑ i, (f Ω i)^l := by
  let P (x : Sample n m × Fin k) := w x.1 / k
  have avg (g : Sample n m → Fin k → ℝ) :
      (∑ x, P x * g x.1 x.2) = (∑ Ω, w Ω * ∑ i, g Ω i) / k := by
    rw [Fintype.sum_prod_type, sum_div]
    exact sum_congr rfl fun Ω _ => by simp only [P, ← sum_div, ← mul_sum, div_mul_eq_mul_div]
  have total : (∑ x, P x) = 1 := by
    have h := avg (fun _ _ => 1)
    simpa [hw.2, ← sum_mul, hk.ne'] using h
  have j := Real.pow_arith_mean_le_arith_mean_pow univ P (fun x => f x.1 x.2)
    (fun x _ => div_nonneg (hw.1 x.1) hk.le) total (fun x _ => pos _ _) l
  rw [avg f, avg (fun Ω i => (f Ω i)^l)] at j
  rw [mul_comm, ← le_div_iff₀ hk]
  refine le_trans (pow_le_pow_left₀ hz ?_ _) j
  rwa [le_div_iff₀ hk,mul_comm]

private theorem expected_avoidance (hm : 0 < m) (hn : 0 < n) (hw : IsLaw w)
    (hb : cost w ≤ 8*b) (small : 2^20 * b ≤ entryRate n m r δ)
    (F : Geometry n m r) :
    (F.k:ℝ)*(1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/r⌉₊ ≤
      ∑ Ω, w Ω * ∑ i, (max 0 (1 - 2*((observed Ω (F.rows i)).card:ℝ)/m))^⌈(m:ℝ)/r⌉₊ := by
  have many : (n:ℝ) ≤ 4*F.k := by exact_mod_cast F.many
  have kp : (0:ℝ) < F.k := by exact_mod_cast (show 0 < F.k by have := F.many; omega)
  have cap := (le_min_iff.mp small).1
  rw [Nat.cast_mul] at cap
  have nn : 0 ≤ cost w := sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)
  have bp : 0 ≤ b := by linarith only [nn,hb]
  have prob : 0 ≤ 1-64*b/((n:ℝ)*m) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    norm_num at cap
    linarith only [cap,bp]
  let d (Ω : Sample n m) (i : Fin F.k) := ((observed Ω (F.rows i)).card:ℝ)
  refine average_power hw kp prob (fun Ω i => max 0 (1-2*d Ω i/m))
    (fun _ _ => le_max_left _ _) ?_
  have total : ∑ Ω, w Ω * (∑ i, d Ω i) ≤ 8*b := by
    refine le_trans (b := cost w) (sum_le_sum fun Ω _ =>
      mul_le_mul_of_nonneg_left ?_ (hw.1 Ω)) hb
    unfold d
    exact_mod_cast F.observed_sum Ω
  have cmp : (2/(m:ℝ))*(8*b) ≤ (F.k:ℝ)*(64*b/((n:ℝ)*m)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right many bp]
  calc
    _ ≤ (F.k:ℝ) - (2/m:ℝ)*(∑ Ω, w Ω * (∑ i, d Ω i)) := by
      rw [mul_sub, mul_one]
      exact sub_le_sub_left ((mul_le_mul_of_nonneg_left total (by positivity)).trans cmp) _
    _ = ∑ Ω, w Ω * (∑ i, (1-2*d Ω i/m)) := by
      simp_rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ← sum_div, ← mul_sum, mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hw.2, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ => le_max_right _ _) (hw.1 Ω)

private def block (F : Geometry n m r) (σ : Equiv.Perm (Fin m)) (i : Fin F.k) :=
  F.rows i ×ˢ ((F.cols i).map σ.toEmbedding)

private theorem select_permutation (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hw : IsLaw w) (hb : cost w ≤ 8*b) (small : 2^20*b ≤ entryRate n m r δ)
    (F : Geometry n m r) :
    ∃ σ, (F.k:ℝ)*(1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/r⌉₊ ≤
      ∑ i, chance w (fun Ω => Disjoint Ω (block F σ i)) := by
  have mp : 0 < m := by omega
  have room : 2*⌈(m:ℝ)/r⌉₊ ≤ m+2 := by
    have h : (m:ℝ)/r ≤ (m:ℝ)/2 := div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast hr)
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)
    exact_mod_cast (show 2*(⌈(m:ℝ)/r⌉₊:ℝ) ≤ (m:ℝ)+2 by linarith only [h,c])
  let M := Fintype.card (Equiv.Perm (Fin m))
  have pos : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  let q (σ : Equiv.Perm (Fin m)) := ∑ i, chance w (fun Ω => Disjoint Ω (block F σ i))
  let a := (F.k:ℝ)*(1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/r⌉₊
  have mean : a ≤ (∑ σ, q σ)/M := by
    refine (expected_avoidance mp (by omega) hw hb small F).trans ?_
    let Y (Ω : Sample n m) (i : Fin F.k) (σ : Equiv.Perm (Fin m)) : ℝ :=
      if Disjoint ((F.cols i).map σ.toEmbedding) (observed Ω (F.rows i)) then 1 else 0
    calc
      _ ≤ ∑ Ω, w Ω * ∑ i, ((∑ σ, Y Ω i σ) / M) :=
        sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          perm_avoid mp _ _ (F.width i) room) (hw.1 Ω)
      _ = _ := by
        simp_rw [← sum_div, ← mul_div_assoc]
        rw [← sum_div]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        unfold q
        rw [sum_comm (f := fun σ i => chance w (fun Ω => Disjoint Ω (block F σ i)))]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp [chance, block, disjoint_observed, Y, mul_ite]
  have avg : (∑ _ : Equiv.Perm (Fin m), a) ≤ ∑ σ, q σ := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ pos).mp mean
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨σ,hσ⟩

private theorem bound_hit (hw : IsLaw w) (hi : Independent w)
    (F : Geometry n m r) (σ : Equiv.Perm (Fin m))
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1/2)
    (mean : 2*d ≤ ∑ i, chance w (fun Ω => Disjoint Ω (block F σ i))) :
    chance w (hitsAll (F.family σ).cells) ≤ 1-d := by
  have disj (i j : Fin F.k) (h : i ≠ j) : Disjoint (block F σ i) (block F σ j) := by
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (F.disj i j h)
      (mem_product.mp hi).1 (mem_product.mp hj).1
  refine miss_count_bound w hw.1 hw.2
    (fun Ω i => Disjoint Ω (block F σ i)) _ ?_ ?_ d hd hd1 mean
    (hitsAll (F.family σ).cells) ?_
  · intro i
    unfold chance
    exact sum_congr rfl fun _ _ => by split <;> simp_all
  · intro i j hij
    refine le_trans ?_ (hi.disjoint_miss _ _ (disj i j hij)).le
    unfold chance
    exact le_of_eq (sum_congr rfl fun _ _ => by split <;> simp_all)
  · intro Ω hit
    rintro ⟨i,miss⟩
    exact (F.hit σ Ω).mp hit i ((disjoint_observed _ _ _).mp miss)

/-- A single column permutation makes hitting every hidden rectangle
unlikely. For b ≥ 1 the bound reserves the extra tail of the comparison
with successive weighted draws. -/
theorem independent_hit (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hd1 : δ ≤ 1/10) (hw : IsLaw w) (hi : Independent w)
    (hb : cost w ≤ 8*b) (small : 2^20 * b ≤ entryRate n m r δ) (F : Geometry n m r) :
    ∃ σ, chance w (hitsAll (F.family σ).cells) ≤ 1 - 3*δ ∧
      (1 ≤ b → chance w (hitsAll (F.family σ).cells) ≤ 1 - (3*δ + Real.exp (-(3*b)))) := by
  have nn : 0 ≤ cost w := sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)
  obtain ⟨σ,hσ⟩ := select_permutation hr hrm hmn hw hb small F
  obtain ⟨main,extra⟩ := independent_scale hr hrm hmn F.many hd hd1
    (by linarith only [hb,nn] : 0 ≤ b) small
  refine ⟨σ, bound_hit hw hi F σ _ (by positivity) (by linarith only [hd1]) ?_, ?_⟩
  · exact le_trans (by linarith only [main,hd]) hσ
  intro one
  obtain ⟨error,cap⟩ := extra one
  refine bound_hit hw hi F σ _ (by positivity) (by linarith only [hd1,cap]) ?_
  exact le_trans (by linarith only [main,error]) hσ

end
end MatrixCompletion.Nonadaptive
