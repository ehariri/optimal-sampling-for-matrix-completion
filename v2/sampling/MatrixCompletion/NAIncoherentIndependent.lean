import MatrixCompletion.NAIndependent
import MatrixCompletion.NAHidden
import MatrixCompletion.NASuccessive

/-! # Entrywise lower bounds with undisclosed leverage scores

The permutation can affect the scores. A single mask law must still work
for every permutation in the incoherence class. Capping the product μr
at m gives a uniform argument, including when a column block is a singleton.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Minimax Classical

variable {n m r : ℕ} {μ δ b : ℝ} {w : Weight n m}

open private floor_log confidence_scale transfer_scale from MatrixCompletion.NAIndependentTail in
private theorem narrow_scale {K : ℕ} {ρ : ℝ}
    (hmn : m ≤ n) (many : n ≤ 4*K) (hρ : 2 ≤ ρ) (hρm : ρ ≤ m)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (hb : 0 ≤ b)
    (cap : 2^20*b ≤ (↑(n*m):ℝ))
    (rate : 2^20*b ≤ ρ*n*Real.log (((n:ℝ)+m)/δ)) :
    let a := (K:ℝ) * (1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/ρ⌉₊
    8*δ ≤ a ∧ (1 ≤ b → 8*Real.exp (-(3*b)) ≤ a ∧ 8*Real.exp (-(3*b)) ≤ 1) := by
  have rp : 0 < ρ := by linarith
  have mp := rp.trans_le hρm
  have np := mp.trans_le (Nat.cast_le.mpr hmn)
  have kp : (1:ℝ) ≤ K := by
    have h : 0 < n := by exact_mod_cast np
    exact_mod_cast (show 1 ≤ K by omega)
  rw [Nat.cast_mul] at cap
  norm_num at cap rate
  let z := 64*b/((n:ℝ)*m)
  let x := 256*b/(ρ*n)
  let l := ⌈(m:ℝ)/ρ⌉₊
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : z ≤ 1/2 := by
    unfold z
    rw [div_le_iff₀ (by positivity)]
    linarith only [cap,hb]
  have hl : (l:ℝ) ≤ 2*((m:ℝ)/ρ) := by
    have h : (1:ℝ) ≤ (m:ℝ)/ρ := (one_le_div rp).mpr hρm
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/ρ)).le.trans (by linarith only [h])
  have exp_le : Real.exp (-x) ≤ (1-z)^l := by
    have h : 0 < 1-z := by linarith only [hh]
    rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos h _), Real.log_exp, Real.log_pow]
    have tx : 2*((m:ℝ)/ρ)*(2*z) = x := by unfold z x; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left (floor_log hz hh) (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*z),tx]
  have growth : 4096*x ≤ Real.log (((n:ℝ)+m)/δ) := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [rate]
  have bound := mul_le_mul_of_nonneg_left exp_le (Nat.cast_nonneg K)
  refine ⟨(confidence_scale (by positivity)
    (by exact_mod_cast (show n+m ≤ 8*K by omega)) kp hd hu growth).trans bound,?_⟩
  intro one
  obtain ⟨ht,ho⟩ := transfer_scale hρ (Nat.cast_le.mpr hmn) np kp one cap (show x = _ from rfl)
  exact ⟨ht.trans bound,ho⟩

open private average_power from MatrixCompletion.NAIndependent in
private theorem narrow_expectation (l : ℕ) (hm : 0 < m) (hn : 0 < n) (hw : IsLaw w)
    (hb : cost w ≤ 8*b) (cap : 2^20*b ≤ (↑(n*m):ℝ))
    (F : Geometry n m r) :
    (F.k:ℝ)*(1-64*b/((n:ℝ)*m))^l ≤
      ∑ Ω, w Ω * ∑ i, (max 0 (1 - 2*((observed Ω (F.rows i)).card:ℝ)/m))^l := by
  have many : (n:ℝ) ≤ 4*F.k := by exact_mod_cast F.many
  have kp : (0:ℝ) < F.k := by exact_mod_cast (show 0 < F.k by have := F.many; omega)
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

private def narrowBlock (F : IncoherentGeometry n m r μ) (σ : Equiv.Perm (Fin m)) (i : Fin F.flat.k) :=
  F.flat.rows i ×ˢ ((F.cols i).map σ.toEmbedding)

private theorem select_narrow (hr : 2 ≤ min (μ*r) (m:ℝ)) (hmn : m ≤ n)
    (hw : IsLaw w) (hb : cost w ≤ 8*b) (cap : 2^20*b ≤ (↑(n*m):ℝ))
    (F : IncoherentGeometry n m r μ) :
    ∃ σ, (F.flat.k:ℝ)*(1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/min (μ*r) (m:ℝ)⌉₊ ≤
      ∑ i, chance w (fun Ω => Disjoint Ω (narrowBlock F σ i)) := by
  have rp : 0 < min (μ*r) (m:ℝ) := by linarith
  have mp : 0 < m := by exact_mod_cast rp.trans_le (min_le_right _ _)
  have room : 2*⌈(m:ℝ)/min (μ*r) (m:ℝ)⌉₊ ≤ m+2 := by
    have h : (m:ℝ)/min (μ*r) (m:ℝ) ≤ (m:ℝ)/2 := div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by norm_num) hr
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/min (μ*r) (m:ℝ))
    exact_mod_cast (show 2*(⌈(m:ℝ)/min (μ*r) (m:ℝ)⌉₊:ℝ) ≤ (m:ℝ)+2 by linarith only [h,c])
  let M := Fintype.card (Equiv.Perm (Fin m))
  have pos : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  let q (σ : Equiv.Perm (Fin m)) := ∑ i, chance w (fun Ω => Disjoint Ω (narrowBlock F σ i))
  let a := (F.flat.k:ℝ)*(1-64*b/((n:ℝ)*m))^⌈(m:ℝ)/min (μ*r) (m:ℝ)⌉₊
  have mean : a ≤ (∑ σ, q σ)/M := by
    refine (narrow_expectation _ mp (by omega) hw hb cap F.flat).trans ?_
    let Y (Ω : Sample n m) (i : Fin F.flat.k) (σ : Equiv.Perm (Fin m)) : ℝ :=
      if Disjoint ((F.cols i).map σ.toEmbedding) (observed Ω (F.flat.rows i)) then 1 else 0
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
        rw [sum_comm (f := fun σ i => chance w (fun Ω => Disjoint Ω (narrowBlock F σ i)))]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp [chance, narrowBlock, disjoint_observed, Y, mul_ite]
  have avg : (∑ _ : Equiv.Perm (Fin m), a) ≤ ∑ σ, q σ := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ pos).mp mean
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨σ,hσ⟩

private theorem narrow_bound_hit (hw : IsLaw w) (hi : Independent w)
    (F : IncoherentGeometry n m r μ) (σ : Equiv.Perm (Fin m))
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1/2)
    (mean : 2*d ≤ ∑ i, chance w (fun Ω => Disjoint Ω (narrowBlock F σ i))) :
    chance w (hitsAll (F.family σ).cells) ≤ 1-d := by
  have disj (i j : Fin F.flat.k) (h : i ≠ j) : Disjoint (narrowBlock F σ i) (narrowBlock F σ j) := by
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (F.flat.disj i j h)
      (mem_product.mp hi).1 (mem_product.mp hj).1
  refine miss_count_bound w hw.1 hw.2
    (fun Ω i => Disjoint Ω (narrowBlock F σ i)) _ ?_ ?_ d hd hd1 mean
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


/-- An independent mask misses a designated support under some column
permutation, with a margin to cover the successive-draw comparison. -/
theorem incoherent_independent_hit (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) (hw : IsLaw w) (hi : Independent w)
    (hb : cost w ≤ 8*b) (small : 2^20*b ≤ min (↑(n*m):ℝ) (μ*dimRate n m r δ))
    (F : IncoherentGeometry n m r μ) :
    ∃ σ, chance w (hitsAll (F.family σ).cells) ≤ 1 - 3*δ ∧
      (1 ≤ b → chance w (hitsAll (F.family σ).cells) ≤ 1 - (3*δ + Real.exp (-(3*b)))) := by
  have nn : 0 ≤ cost w := sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)
  let ρ := min (μ*r) (m:ℝ)
  have hρ : 2 ≤ ρ := le_min ((show (2:ℝ) ≤ r by exact_mod_cast hr).trans
    (le_mul_of_one_le_left (by positivity) hμ)) (by exact_mod_cast hr.trans hrm)
  obtain ⟨cap,rate⟩ := le_min_iff.mp small
  have growth : 2^20*b ≤ ρ*n*Real.log (((n:ℝ)+m)/δ) := by
    unfold ρ
    rcases le_total (μ*r) (m:ℝ) with lo|high
    · rw [min_eq_left lo]
      simpa only [dimRate,Nat.cast_mul,mul_assoc] using rate
    rw [min_eq_right high,mul_comm (m:ℝ)]
    refine cap.trans ?_
    rw [Nat.cast_mul]
    refine le_mul_of_one_le_right (by positivity) ?_
    have large : (2:ℝ)*2 ≤ ((n:ℝ)+m)/δ := by
      apply (le_div_iff₀ hd).mpr
      linarith only [hu,show (2:ℝ) ≤ (n:ℝ)+m by exact_mod_cast (show 2 ≤ n+m by omega)]
    have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) large
    rw [Real.log_mul (by norm_num) (by norm_num)] at lg
    linarith only [lg,Real.log_two_gt_d9]
  obtain ⟨σ,hσ⟩ := select_narrow hρ hmn hw hb cap F
  obtain ⟨main,extra⟩ := narrow_scale hmn F.flat.many hρ (min_le_right _ _) hd hu
    (by linarith only [hb,nn] : 0 ≤ b) cap growth
  refine ⟨σ, narrow_bound_hit hw hi F σ _ (by positivity) (by linarith only [hu]) ?_, ?_⟩
  · exact le_trans (by linarith only [main,hd]) hσ
  intro one
  obtain ⟨error,c⟩ := extra one
  refine narrow_bound_hit hw hi F σ _ (by positivity) (by linarith only [hu,c]) ?_
  exact le_trans (by linarith only [main,error]) hσ

/-- For a single independent law that must work for the whole class,
the expected number of entries must pay the dimension logarithm. -/
theorem hidden_independent_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (hw : IsLaw w) (hi : Independent w) (ok : HiddenSolves r μ δ w) :
    min (↑(n*m):ℝ) (μ*dimRate n m r δ) / 2^20 < cost w := by
  obtain ⟨F⟩ := incoherent_geometry (by omega : 0 < r) hrm hmn hμ
  have nn : 0 ≤ cost w := sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)
  by_contra! small
  obtain ⟨σ,bad,_⟩ := incoherent_independent_hit (b := cost w) hr hrm hmn hμ hd hu hw hi
    (by linarith only [nn]) (by linarith only [small]) F
  linarith only [bad,ok.hits (F.family σ),hd]

/-- The same lower bound holds when the design uses successive weighted
draws without replacement. -/
theorem hidden_successive_lower {k : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (h : Successive w k) (ok : HiddenSolves r μ δ w) :
    min (↑(n*m):ℝ) (μ*dimRate n m r δ) / 2^20 < cost w := by
  obtain ⟨F⟩ := incoherent_geometry (by omega : 0 < r) hrm hmn hμ
  have eq := fixed_cost h.isLaw h.fixed
  have low := hidden_feasible_lower .mean hr hrm hmn hμ hd hu
    (show HiddenFeasible .mean n m r μ δ (cost w) from
      ⟨w,h.isLaw,fun _ => ⟨k,h.fixed⟩,le_rfl,ok⟩)
  have pos := hiddenRate_pos (by omega : 0 < r) hrm hmn hμ hd hu
  have kp : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith only [eq,low,pos])
  by_contra! small
  obtain ⟨v,hv,hi,cc,cmp⟩ := successive_comparison h
  obtain ⟨σ,_,extra⟩ := incoherent_independent_hit hr hrm hmn hμ hd hu hv hi cc
    (by linarith only [eq,small]) F
  have bad := extra (by exact_mod_cast kp)
  have transfer := cmp (hitsAll (F.family σ).cells)
    (fun _ _ sub => hitsAll_increasing _ _ _ sub)
  rw [neg_mul] at transfer
  linarith only [transfer,bad,ok.hits (F.family σ),hd]

end
end MatrixCompletion.Nonadaptive
