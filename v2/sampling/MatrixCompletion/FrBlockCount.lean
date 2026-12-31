import MatrixCompletion.FrBlockTuple

/-! # Averaging incidences over independent row and column relabelings -/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section
open Finset Classical

variable {n m r a b d c k : ℕ} {δ : ℝ} {w : Weight n m}
    (S : FrBlock n r a) (T : FrBlock m r b)

private abbrev Labels (n m : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

/-- The probability of each candidate tuple is bounded by multiplying
the two single-side bounds. Repeated endpoints contribute zero. -/
private theorem tuple_bound (hn : 0 < n) (hm : 0 < m) {Ω : Sample n m}
    (x : Fin r × Fin d → Ω) :
    (∑ p : Labels n m, if (S.relabel p.1).Good (T.relabel p.2) Ω x then (1:ℝ) else 0) ≤
      Fintype.card (Labels n m) * ((6*(a:ℝ)/n)*(6*(b:ℝ)/m))^(r*d) := by
  by_cases hg : Function.Injective (fun i => (x i).val.1) ∧
      Function.Injective (fun i => (x i).val.2)
  · let f (σ : Equiv.Perm (Fin n)) : ℝ :=
      if ∀ i, σ (x i).val.1 ∈ S.sets i.1 then 1 else 0
    let g (τ : Equiv.Perm (Fin m)) : ℝ :=
      if ∀ i, τ (x i).val.2 ∈ T.sets i.1 then 1 else 0
    have he (p : Labels n m) :
        (if (S.relabel p.1).Good (T.relabel p.2) Ω x then (1:ℝ) else 0) = f p.1 * g p.2 := by
      simp only [Good,hg.1,hg.2,true_and,mem_relabel,f,g]
      simp only [ite_and, ite_mul, one_mul,zero_mul]
    simp_rw [he]
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum]
    have p := perm_bound hn (fun i : Fin r × Fin d => S.sets i.1) (fun _ => S.size _)
      _ hg.1
    have q := perm_bound hm (fun i : Fin r × Fin d => T.sets i.1) (fun _ => T.size _)
      _ hg.2
    have nn : 0 ≤ ∑ τ, g τ := sum_nonneg fun _ _ => by unfold g; split <;> norm_num
    refine (mul_le_mul p q nn (by positivity)).trans_eq ?_
    simp only [Labels, Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_pow]
    ring
  · have he (p : Labels n m) : ¬ (S.relabel p.1).Good (T.relabel p.2) Ω x :=
      fun h => hg ⟨h.1,h.2.1⟩
    simp only [if_neg (he _),sum_const_zero]
    positivity

/-- Average over labels for a single mask of k entries. -/
private theorem mask_bound (hn : 0 < n) (hm : 0 < m)
    (choices : ∀ (U : FrBlock n r a) (V : FrBlock m r b) (Ω : Sample n m),
      U.Covered V Ω → U.Choices V Ω d c) (Ω : Sample n m) (hk : Ω.card = k) :
    (∑ p : Labels n m,
      if (S.relabel p.1).Covered (T.relabel p.2) Ω then (c:ℝ)^r else 0) ≤
      Fintype.card (Labels n m) * ((k:ℝ)*(6*a/n)*(6*b/m))^(r*d) := by
  calc
    _ ≤ ∑ p : Labels n m, ∑ x : Fin r × Fin d → Ω,
        if (S.relabel p.1).Good (T.relabel p.2) Ω x then (1:ℝ) else 0 := by
          refine sum_le_sum fun p _ => ?_
          split
          · rename_i cov
            exact choices_count _ _ (choices _ _ _ cov)
          · exact sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
    _ = ∑ x : Fin r × Fin d → Ω, ∑ p : Labels n m,
        if (S.relabel p.1).Good (T.relabel p.2) Ω x then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _x : Fin r × Fin d → Ω, Fintype.card (Labels n m) *
        ((6*(a:ℝ)/n)*(6*(b:ℝ)/m))^(r*d) :=
          sum_le_sum fun x _ => S.tuple_bound T hn hm x
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin,hk,nsmul_eq_mul,Nat.cast_pow]
      simp only [mul_pow]
      ring

include S T in
/-- The common incidence comparison for d = 1 and d = 2.
The bound applies to any common law on masks of size k. -/
theorem incidence (hn : 0 < n) (hm : 0 < m) (hw : IsLaw w) (hk : Fixed w k)
    (covers : ∀ (U : FrBlock n r a) (V : FrBlock m r b),
      1-δ ≤ chance w (U.Covered V))
    (choices : ∀ (U : FrBlock n r a) (V : FrBlock m r b) (Ω : Sample n m),
      U.Covered V Ω → U.Choices V Ω d c) :
    (1-δ)*(c:ℝ)^r ≤ ((k:ℝ)*(6*a/n)*(6*b/m))^(r*d) := by
  let N := (Fintype.card (Labels n m) : ℝ)
  let L (p : Labels n m) (Ω : Sample n m) :=
    if (S.relabel p.1).Covered (T.relabel p.2) Ω then (c:ℝ)^r else 0
  apply le_of_mul_le_mul_left _ (show 0 < N by unfold N; positivity)
  calc
    _ = ∑ _p : Labels n m, (1-δ) * (c:ℝ)^r := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ p : Labels n m, ∑ Ω, w Ω * L p Ω := by
      apply sum_le_sum
      intro p _
      refine (mul_le_mul_of_nonneg_right
        (covers (S.relabel p.1) (T.relabel p.2)) (by positivity : 0 ≤ (c:ℝ)^r)).trans_eq ?_
      simp only [chance, L, sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
    _ = ∑ Ω, w Ω * ∑ p, L p Ω := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ Ω, w Ω * (N * ((k:ℝ)*(6*a/n)*(6*b/m))^(r*d)) := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases he : w Ω = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_left (S.mask_bound T hn hm choices Ω (hk Ω he)) (hw.1 Ω)
    _ = _ := by rw [← sum_mul, hw.2, one_mul]

end
end MatrixCompletion.Nonadaptive.FrBlock
