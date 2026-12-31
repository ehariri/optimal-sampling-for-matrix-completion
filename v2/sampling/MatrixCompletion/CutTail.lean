import MatrixCompletion.NABernoulli

/-! # A factorial tail bound for independent inclusion

A mask with at least d positions contains at least d! ordered tuples of
distinct positions. Count their expected number using independence.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical
variable {n m : ℕ}

/-- All positions of a given set are observed with the product of their
individual probabilities. -/
theorem bern_contains (p : Entry n m → ℝ) (S : Sample n m) :
    chance (bern p) (fun Ω => S ⊆ Ω) = ∏ e ∈ S, p e := by
  let c : Sample n m ≃ Sample n m := ⟨compl,compl,compl_compl,compl_compl⟩
  have miss := bern_miss (fun e => 1 - p e) S
  simp only [sub_sub_cancel] at miss
  rw [← miss,chance,chance,← c.sum_comp]
  refine sum_congr rfl fun Ω _ => ?_
  have iff : S ⊆ Ωᶜ ↔ Disjoint Ω S := le_compl_iff_disjoint_left (a := S) (b := Ω)
  simp only [show c Ω = Ωᶜ from rfl,iff,bern,compl_compl,sub_sub_cancel,mul_comm]

private theorem tuple_count {d : ℕ} (Ω : Sample n m) (hd : d ≤ Ω.card) :
    d.factorial ≤ (univ.filter (fun f : Fin d → Entry n m =>
      Function.Injective f ∧ univ.image f ⊆ Ω)).card := by
  obtain ⟨g⟩ : Nonempty (Fin d ↪ ↥Ω) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hd)
  have count : (univ : Finset (Equiv.Perm (Fin d))).card = d.factorial := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← count]
  apply card_le_card_of_injOn (fun σ i => (g (σ i)).val)
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · exact Subtype.val_injective.comp (g.injective.comp σ.injective)
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (g (σ i)).property
  · intro σ _ τ _ he
    apply Equiv.ext
    intro i
    exact g.injective (Subtype.ext (congrFun he i))

/-- For a Poisson binomial variable of mean b the upper tail at d is at
most b^d/d!. The bound also holds at d = 0 and for deterministic entries. -/
theorem bern_factorial (p : Entry n m → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hp' : ∀ e, p e ≤ 1) (d : ℕ) :
    chance (bern p) (fun Ω => d ≤ Ω.card) * (d.factorial:ℝ) ≤ (∑ e, p e)^d := by
  let good (Ω : Sample n m) (f : Fin d → Entry n m) :=
    Function.Injective f ∧ univ.image f ⊆ Ω
  have nn := (bern_law p hp hp').1
  calc
    _ ≤ ∑ Ω, ∑ f, if good Ω f then bern p Ω else 0 := by
      rw [chance,sum_mul]
      refine sum_le_sum fun Ω _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (bern p Ω)]
      by_cases hd : d ≤ Ω.card
      · rw [if_pos hd]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tuple_count Ω hd)) (nn Ω)
      rw [if_neg hd,zero_mul]
      exact mul_nonneg (nn Ω) (Nat.cast_nonneg _)
    _ = ∑ f, ∑ Ω, if good Ω f then bern p Ω else 0 := sum_comm
    _ ≤ _ := by
      rw [Fintype.sum_pow]
      refine sum_le_sum fun f _ => ?_
      by_cases inj : Function.Injective f
      · simp only [good,inj,true_and]
        rw [← prod_image inj.injOn]
        refine le_of_eq (Eq.trans ?_ (bern_contains p (univ.image f)))
        unfold chance
        refine sum_congr rfl fun Ω _ => ?_
        by_cases h : univ.image f ⊆ Ω <;> simp [h]
      simp only [good,inj,false_and,if_false,sum_const_zero]
      exact prod_nonneg fun _ _ => hp _

end MatrixCompletion.Nonadaptive
