import MatrixCompletion.HigherEntryCode

/-! # Averaging over the active column labels -/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Leverage

variable {n m r h d w s k : ℕ} {b δ : ℝ}
variable (L : Layout n m r h d w s)

private theorem sum_index (d : ℕ) (f : Fin h → ℝ) :
    ∑ i, f (idx d h i).2 = (d:ℝ)*∑ i, f i := by
  rw [(idx d h).sum_comp (fun p => f p.2),Fintype.sum_prod_type]
  simp

private theorem sum_rows (f : Entry n m → ℝ) (nn : ∀ e, 0 ≤ f e) :
    ∑ i, ∑ j, f (row L i,L.col j) ≤ ∑ e, f e := by
  let e : (Fin h × Fin s) ↪ Entry n m :=
    ⟨fun p => (row L p.1,L.col p.2),by
      intro p q eq
      exact Prod.ext (Sum.inl.inj (L.e.injective (Prod.mk.inj eq).1))
        (L.col.injective (Prod.mk.inj eq).2)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ (univ.map e))
    (fun i _ _ => nn i))
  rw [sum_map,Fintype.sum_prod_type]
  exact le_rfl

open scoped Fin.CommRing in
private theorem iid_mean (hs : s = r*w) (rp : 0 < r) (wp : 0 < w) (hp : 0 < h)
    (p : Law n m) :
    ∃ σ : Perm s, (∑ i, ∑ e ∈ block L σ i, p.prob e) ≤ (↑(d*h):ℝ) * (1/((r:ℝ)*h)) := by
  have sp : 0 < s := by rw [hs]; positivity
  letI : NeZero s := ⟨sp.ne'⟩
  let mass (i : Fin h) := ∑ j, p.prob (row L i,L.col j)
  let cost (t : Fin s) := ∑ i, ∑ e ∈ block L (Equiv.addLeft t) i, p.prob e
  have sum : ∑ t, cost t = (w:ℝ) * ((d:ℝ) * ∑ i, mass i) := by
    unfold cost
    rw [sum_comm,← sum_index d mass,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [block,sum_product,sum_singleton,slice,sum_map,Equiv.coe_toEmbedding]
    rw [sum_comm]
    have one (j : Fin s) :
        ∑ t, p.prob (row L (idx d h i).2, L.col (Equiv.addLeft t j)) =
          mass (idx d h i).2 :=
      Equiv.sum_comp (Equiv.addRight j) (fun t => p.prob (row L (idx d h i).2,L.col t))
    simp only [one,sum_const,nsmul_eq_mul,L.size]
  let target := (↑(d*h):ℝ) * (1/((r:ℝ)*h))
  have avg : ∑ t, cost t ≤ ∑ _ : Fin s, target := by
    rw [sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have bound : ∑ i, mass i ≤ 1 := (sum_rows L p.prob p.nonneg).trans p.mass.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
      (Nat.cast_nonneg d)) (Nat.cast_nonneg w)).trans_eq ?_
    unfold target
    rw [hs]
    push_cast
    field_simp
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨Equiv.addLeft t,ht⟩

open private mean_power from MatrixCompletion.LevMean in
open private miss_exp from MatrixCompletion.HigherEntrySigns in
theorem iid_misses (hs : s = r*w) (hr : 2 ≤ r) (wp : 0 < w) (hp : 0 < h)
    (dp : 0 < d) (half : n ≤ 2*h) (np : 0 < n) (p : Law n m) (k : ℕ) :
    ∃ σ : Perm s, (↑(d*h):ℝ)*Real.exp (-(4*(k:ℝ)/((r:ℝ)*n))) ≤
      ∑ i, (1-∑ e ∈ block L σ i, p.prob e)^k := by
  have rp : 0 < r := by omega
  obtain ⟨σ,sum⟩ := iid_mean L hs rp wp hp p
  let u (i) := ∑ e ∈ block L σ i, p.prob e
  have upper (i) : u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have kp : 0 < (↑(d*h):ℝ) := by positivity
  have ub : (∑ i, u i)/↑(d*h) ≤ 1/((r:ℝ)*h) := by
    rw [div_le_iff₀' kp]
    exact sum
  have two : (2:ℝ) ≤ (r:ℝ)*h := by exact_mod_cast hr.trans (Nat.le_mul_of_pos_right _ hp)
  refine ⟨σ,le_trans ?_ (mean_power kp u upper)⟩
  apply mul_le_mul_of_nonneg_left _ kp.le
  refine miss_exp (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun e _ => p.nonneg e) kp.le)
    (ub.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [two]))) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ub (by norm_num))
    (Nat.cast_nonneg k)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*h by exact_mod_cast half)
    (Nat.cast_nonneg (α:=ℝ) k)]

private def obs (Ω : Sample n m) (i : Fin h) : Finset (Fin s) :=
  univ.filter fun j => (row L i,L.col j) ∈ Ω

private theorem obs_count (Ω : Sample n m) :
    ∑ i, ((obs L Ω i).card:ℝ) ≤ Ω.card := by
  have le := sum_rows L (fun e => if e ∈ Ω then (1:ℝ) else 0)
    (fun _ => ite_nonneg zero_le_one le_rfl)
  simpa only [sum_boole,obs,filter_mem_eq_inter,univ_inter] using le

private theorem avoid (σ : Perm s) (Ω : Sample n m) (i : Fin (d*h)) :
    Disjoint Ω (block L σ i) ↔
      Disjoint ((L.J (Fin.castLE L.pad (idx d h i).1)).map σ.toEmbedding)
        (obs L Ω (idx d h i).2) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro hd j hj hj'
    exact hd (mem_filter.mp hj').2
      (mem_product.mpr ⟨mem_singleton_self _,mem_map.mpr ⟨j,hj,rfl⟩⟩)
  · rintro hd ⟨a,b⟩ hΩ hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hmem
    obtain ⟨j,hj,he⟩ := mem_map.mp hb
    have ea : a = row L (idx d h i).2 := mem_singleton.mp ha
    have eb : L.col j = b := he
    exact hd hj (mem_filter.mpr ⟨mem_univ _,by rw [← ea,eb]; exact hΩ⟩)

open private average_power from MatrixCompletion.NAIndependent in
private theorem avoidance {v : Weight n m} (hv : IsLaw v) (hb : cost v ≤ b)
    (dp : 0 < d) (hp : 0 < h) (sp : 0 < s) (cap : 4*b ≤ (h:ℝ)*s) :
    (↑(d*h):ℝ)*(1-2*b/((h:ℝ)*s))^w ≤
      ∑ Ω, v Ω * ∑ i, (max 0 (1-2*((obs L Ω (idx d h i).2).card:ℝ)/s))^w := by
  let u (Ω : Sample n m) (i : Fin (d*h)) := ((obs L Ω (idx d h i).2).card:ℝ)
  have kp : (0:ℝ) < ↑(d*h) := by positivity
  have pos : 0 ≤ 1-2*b/((h:ℝ)*s) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [cap,show 0 ≤ (h:ℝ)*s by positivity]
  refine average_power hv kp pos (fun Ω i => max 0 (1-2*u Ω i/s))
    (fun _ _ => le_max_left _ _) ?_
  have total : ∑ Ω, v Ω * ∑ i, u Ω i ≤ (d:ℝ)*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d))
    rw [cost,mul_sum]
    refine sum_le_sum fun Ω _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hv.1 Ω)
    rw [show ∑ i, u Ω i = (d:ℝ)*∑ i, ((obs L Ω i).card:ℝ) from sum_index d (fun i => ((obs L Ω i).card:ℝ))]
    exact mul_le_mul_of_nonneg_left (obs_count L Ω) (Nat.cast_nonneg d)
  have cmp : (2/(s:ℝ))*(d*b) = (↑(d*h):ℝ)*(2*b/((h:ℝ)*s)) := by
    push_cast
    field_simp
  calc
    _ ≤ (↑(d*h):ℝ) - (2/s:ℝ)*(∑ Ω, v Ω * (∑ i, u Ω i)) := by
      rw [mul_sub,mul_one,← cmp]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left total (by positivity)) _
    _ = ∑ Ω, v Ω * ∑ i, (1-2*u Ω i/s) := by
      simp_rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        ← sum_div,← mul_sum,mul_sub]
      rw [sum_sub_distrib,← sum_mul,hv.2,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ => le_max_right _ _) (hv.1 Ω)

open private miss_exp from MatrixCompletion.HigherEntrySigns in
theorem perm_misses {v : Weight n m} (hv : IsLaw v) (hb : cost v ≤ b)
    (dp : 0 < d) (hp : 0 < h) (wp : 0 < w) (hr : 2 ≤ r) (np : 0 < n)
    (hs : s = r*w) (half : n ≤ 2*h) (cap : 4*b ≤ (h:ℝ)*s) :
    ∃ σ : Perm s, (↑(d*h):ℝ)*Real.exp (-(8*b/((r:ℝ)*n))) ≤
      ∑ i, chance v (fun Ω => Disjoint Ω (block L σ i)) := by
  have rp : 0 < r := by omega
  have sp : 0 < s := by rw [hs]; positivity
  have nn : 0 ≤ b :=
    (sum_nonneg fun Ω _ => mul_nonneg (hv.1 Ω) (Nat.cast_nonneg Ω.card)).trans hb
  have pow := miss_exp (k:=w) (x:=2*b/((h:ℝ)*s)) (y:=8*b/((r:ℝ)*n))
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith only [cap])) (by
      rw [hs,Nat.cast_mul]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*h by exact_mod_cast half) nn])
  have room : 2*w ≤ s+2 := by
    have := Nat.mul_le_mul_right w hr
    omega
  let M := Fintype.card (Perm s)
  have pos : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  let q (σ : Perm s) := ∑ i, chance v (fun Ω => Disjoint Ω (block L σ i))
  let a := (↑(d*h):ℝ)*Real.exp (-(8*b/((r:ℝ)*n)))
  have mean : a ≤ (∑ σ, q σ)/M := by
    refine (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg _)).trans
      ((avoidance L hv hb dp hp sp cap).trans ?_)
    let Y (Ω : Sample n m) (i : Fin (d*h)) (σ : Perm s) : ℝ :=
      if Disjoint ((L.J (Fin.castLE L.pad (idx d h i).1)).map σ.toEmbedding)
        (obs L Ω (idx d h i).2) then 1 else 0
    calc
      _ ≤ ∑ Ω, v Ω * ∑ i, ((∑ σ, Y Ω i σ) / M) :=
        sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          perm_avoid sp _ _ (L.size _).le room) (hv.1 Ω)
      _ = _ := by
        simp_rw [← sum_div,← mul_div_assoc]
        rw [← sum_div]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        unfold q
        rw [sum_comm (f := fun σ i => chance v (fun Ω => Disjoint Ω (block L σ i)))]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp [chance,avoid,Y,mul_ite]
  have avg : (∑ _ : Perm s, a) ≤ ∑ σ, q σ := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ pos).mp mean
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨σ,hσ⟩

end
end MatrixCompletion.Nonadaptive.Tall
