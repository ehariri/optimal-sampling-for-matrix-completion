import MatrixCompletion.FrBlockBase

/-! # Bounding incidences under a uniform permutation of the labels -/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section
open Finset Classical

variable {ι : Type} [Fintype ι] {n d a : ℕ}

/-- Comparing any two lists of distinct labels by a permutation. -/
private theorem move (x y : ι ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (x i) = y i := by
  let e := x.toEquivRange.symm.trans y.toEquivRange
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (show x i ∈ Set.range x from ⟨i,rfl⟩)]
  change (y.toEquivRange (x.toEquivRange.symm (x.toEquivRange i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every ordered tuple of distinct positions has the same distribution
after permuting. Drop injectivity of the chosen images for an upper bound. -/
private theorem perm_card (S : ι → Finset (Fin n)) (size : ∀ i, (S i).card = a)
    (x : ι ↪ Fin n) :
    n.descFactorial (Fintype.card ι) *
      Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, σ (x i) ∈ S i} ≤
      a ^ Fintype.card ι * Fintype.card (Equiv.Perm (Fin n)) := by
  choose p hp using fun y : ι ↪ Fin n => move y x
  let Good := {σ : Equiv.Perm (Fin n) // ∀ i, σ (x i) ∈ S i}
  let f : (ι ↪ Fin n) × Good → ((i : ι) → S i) × Equiv.Perm (Fin n) :=
    fun z => (fun i => ⟨z.2.val (x i),z.2.property i⟩, (p z.1).trans z.2.val)
  have inj : Function.Injective f := by
    rintro ⟨y,σ⟩ ⟨z,τ⟩ he
    have eq : (p y).trans σ.val = (p z).trans τ.val := (Prod.mk.inj he).2
    have yz : y = z := by
      ext i : 1
      apply ((p z).trans τ.val).injective
      calc
        _ = (p y).trans σ.val (y i) := by rw [eq]
        _ = σ.val (x i) := by rw [Equiv.trans_apply,hp]
        _ = τ.val (x i) := congrArg Subtype.val (congrFun (Prod.mk.inj he).1 i)
        _ = (p z).trans τ.val (z i) := by rw [Equiv.trans_apply,hp]
    subst z
    have στ : σ.val = τ.val := by
      ext i : 1
      simpa using Equiv.congr_fun eq ((p y).symm i)
    rw [Subtype.ext στ]
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_pi] at h
  simpa only [Fintype.card_coe,size,prod_const,card_univ] using h

/-- The falling factorial loses only a constant factor per requested
position. For short lists each term is large. For long lists use d!. -/
private theorem desc_lower (le : d ≤ n) :
    ((n:ℝ)/6)^d ≤ (n.descFactorial d : ℝ) := by
  by_cases short : 2*d ≤ n
  · have h : (n:ℝ)/6 ≤ ↑(n+1-d) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
      exact_mod_cast (show n ≤ (n+1-d)*6 by omega)
    exact (pow_le_pow_left₀ (by positivity) h d).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial n d)
  have fact : ((d:ℝ)/3)^d ≤ d.factorial := by
    rw [div_pow, div_le_iff₀ (by positivity),mul_comm (d.factorial:ℝ)]
    have hp : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    have h := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp (d:ℝ) (by positivity) d)
    have h' : Real.exp (d:ℝ) ≤ 3^d := by
      rw [← mul_one (d:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) d
    exact h.trans (mul_le_mul_of_nonneg_right h' hp.le)
  have h : (n:ℝ)/6 ≤ d/3 := by
    have : (n:ℝ) ≤ 2*d := by exact_mod_cast (show n ≤ 2*d by omega)
    linarith
  refine (pow_le_pow_left₀ (by positivity) h d).trans (fact.trans ?_)
  have h' := Nat.descFactorial_le d le
  rw [Nat.descFactorial_self] at h'
  exact_mod_cast h'

/-- Probability bound for a fixed list with distinct endpoints. -/
theorem perm_bound (hn : 0 < n) (S : ι → Finset (Fin n))
    (size : ∀ i, (S i).card = a) (x : ι → Fin n) (inj : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), if ∀ i, σ (x i) ∈ S i then (1:ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (6*a/n)^Fintype.card ι := by
  let G := {σ : Equiv.Perm (Fin n) // ∀ i, σ (x i) ∈ S i}
  let N := Fintype.card (Equiv.Perm (Fin n))
  let d := Fintype.card ι
  have count : (n.descFactorial d:ℝ) * Fintype.card G ≤ (a:ℝ)^d * N :=
    by exact_mod_cast perm_card S size ⟨x,inj⟩
  have le : d ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x inj
  have id : (∑ σ : Equiv.Perm (Fin n), if ∀ i, σ (x i) ∈ S i then (1:ℝ) else 0) =
      (Fintype.card G : ℝ) := by
    simp [G,Fintype.card_subtype]
  rw [id,show 6*(a:ℝ)/n = a/(n/6:ℝ) by ring,div_pow,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm,mul_comm _ ((a:ℝ)^Fintype.card ι)]
  exact (mul_le_mul_of_nonneg_right (desc_lower le) (Nat.cast_nonneg _)).trans count

end
end MatrixCompletion.Nonadaptive.FrBlock
