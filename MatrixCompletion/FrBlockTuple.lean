import MatrixCompletion.FrBlockPerm

/-! # Ordered lists of one or two observed edges in each block -/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section
open Finset Classical

variable {n m r a b d c : ℕ} {Ω : Sample n m}
    (S : FrBlock n r a) (T : FrBlock m r b)

/-- Each block admits c choices of d observations with distinct endpoints. -/
def Choices (Ω : Sample n m) (d c : ℕ) : Prop :=
  ∀ i : Fin r, ∃ e : Fin c ↪ (Fin d → Ω), ∀ z,
    Function.Injective (fun j => (e z j).val.1) ∧
    Function.Injective (fun j => (e z j).val.2) ∧
    ∀ j, (e z j).val.1 ∈ S.sets i ∧ (e z j).val.2 ∈ T.sets i

theorem choices_one (cov : S.Covered T Ω) : S.Choices T Ω 1 a := by
  intro i
  let t : Fin a ≃ S.sets i := Fintype.equivOfCardEq (by simp [S.size])
  choose f ht he using fun z : Fin a => (cov i).1 _ (t z).property
  let e (z : Fin a) (_ : Fin 1) : Ω := ⟨((t z).val,f z), he z⟩
  have inj : Function.Injective e := by
    intro x y h
    exact t.injective (Subtype.ext (congrArg (fun u : Ω => u.val.1) (congrFun h 0)))
  exact ⟨⟨e,inj⟩,fun z => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨(t z).property,ht z⟩⟩⟩

theorem choices_two (cov : S.Covered T Ω) : S.Choices T Ω 2 ((a-1)*(b-1)) := by
  intro i
  let D := activePairs (S.sets i) (T.sets i) Ω
  obtain ⟨f⟩ : Nonempty (Fin ((a-1)*(b-1)) ↪ D) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    simpa only [S.size,T.size] using activePairs_lower (cov i)
  let edge (z : D) (j : Fin 2) : Ω :=
    if j = 0 then ⟨z.val.1,(mem_product.mp (mem_filter.mp z.property).1).1⟩
    else ⟨z.val.2,(mem_product.mp (mem_filter.mp z.property).1).2⟩
  have inj : Function.Injective edge := by
    intro p q he
    apply Subtype.ext
    apply Prod.ext
    · simpa [edge] using congrArg Subtype.val (congrFun he 0)
    · simpa [edge] using congrArg Subtype.val (congrFun he 1)
  refine ⟨f.trans ⟨edge,inj⟩,fun z => ?_⟩
  obtain ⟨u,v,hu,gu,hv,gv⟩ := (mem_filter.mp (f z).property).2
  change Function.Injective (fun j => (edge (f z) j).val.1) ∧
    Function.Injective (fun j => (edge (f z) j).val.2) ∧
    ∀ j, (edge (f z) j).val.1 ∈ S.sets i ∧ (edge (f z) j).val.2 ∈ T.sets i
  refine ⟨?_,?_,?_⟩
  · intro j l
    fin_cases j <;> fin_cases l <;> simp [edge,u,u.symm]
  · intro j l
    fin_cases j <;> fin_cases l <;> simp [edge,v,v.symm]
  · intro j
    fin_cases j <;> simp [edge, hu,gu,hv,gv]

/-- All selected endpoints must lie in their prescribed blocks. -/
def Good (Ω : Sample n m) (x : Fin r × Fin d → Ω) : Prop :=
  Function.Injective (fun i => (x i).val.1) ∧
  Function.Injective (fun i => (x i).val.2) ∧
  (∀ i, (x i).val.1 ∈ S.sets i.1) ∧ (∀ i, (x i).val.2 ∈ T.sets i.1)

private theorem global_inj (x : Fin r → Fin d → Fin n) (inj : ∀ i, Function.Injective (x i))
    (inside : ∀ i j, x i j ∈ S.sets i) : Function.Injective (fun z : Fin r × Fin d => x z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨l,k⟩ eq
  change x i j = x l k at eq
  by_cases same : i = l
  · subst l
    rw [inj i eq]
  exact (disjoint_left.mp (S.disj _ _ same) (inside i j) (eq.symm ▸ inside l k)).elim

/-- Multiply the independent choices available in disjoint blocks. -/
theorem choices_count (choices : S.Choices T Ω d c) :
    (c:ℝ)^r ≤ ∑ x : Fin r × Fin d → Ω, if S.Good T Ω x then (1:ℝ) else 0 := by
  choose e he using choices
  let f (z : Fin r → Fin c) (i : Fin r × Fin d) := e i.1 (z i.1) i.2
  have inj : Function.Injective f := by
    intro z z' eq
    exact funext fun i => (e i).injective (funext fun j => congrFun eq (i,j))
  have good (z) : S.Good T Ω (f z) := by
    refine ⟨S.global_inj (fun i j => (e i (z i) j).val.1) (fun i => (he i _).1)
      (fun i j => ((he i _).2.2 j).1),?_,fun i => ((he _ _).2.2 _).1,
      fun i => ((he _ _).2.2 _).2⟩
    exact T.global_inj (fun i j => (e i (z i) j).val.2) (fun i => (he i _).2.1)
      (fun i j => ((he i _).2.2 j).2)
  have h := Fintype.card_le_of_injective (fun z => (⟨f z,good z⟩ : {x // S.Good T Ω x}))
    (fun _ _ h => inj (congrArg Subtype.val h))
  rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_fin,Fintype.card_subtype] at h
  rw [← Nat.cast_pow, ← sum_filter,sum_const, nsmul_eq_mul,mul_one]
  exact_mod_cast h

end
end MatrixCompletion.Nonadaptive.FrBlock
