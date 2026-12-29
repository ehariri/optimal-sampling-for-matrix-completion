import MatrixCompletion.BorDimensionConnected

/-! # Constrained projector dimension for arbitrary support graphs -/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Finset Classical Matrix Module
variable {ι : Type} [Fintype ι] {P Q : Matrix ι ι ℝ} {s : ι → Prop}

private def block (A : Matrix ι ι ℝ) (t : ι → Prop) : Matrix (Subtype t) (Subtype t) ℝ :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype ι] in
private theorem complement (hs : separated P s) : separated P (fun i => ¬s i) :=
  fun i j h => not_congr (hs i j h)

private theorem block_mul [DecidablePred s] (hs : separated P s) (A : Matrix ι ι ℝ) :
    block (P*A) s = block P s * block A s := by
  ext i j
  change (P*A) i.val j.val = _
  rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype s (fun k => P i.val k * A k j.val)]
  have zero : ∑ k : {k // ¬s k}, P i.val k.val * A k.val j.val = 0 := by
    apply sum_eq_zero
    intro k _
    have z : P i.val k.val = 0 := by
      by_contra h
      exact k.property ((hs i.val k.val h).mp i.property)
    rw [z,zero_mul]
  rw [zero,add_zero]
  rfl

private theorem block_idemp [DecidablePred s] (hs : separated P s) (idemp : P*P=P) :
    block P s * block P s = block P s := by rw [← block_mul hs,idemp]

omit [Fintype ι] in
private theorem block_symm (symm : P.transpose = P) (s : ι → Prop) :
    (block P s).transpose = block P s :=
  congrArg (fun X => block X s) symm

omit [Fintype ι] in
/-- A cut within a block is also a cut of the original matrix. -/
private theorem block_sep (hs : separated P s) (hq : ∀ t, separated P t → separated Q t)
    (t : Subtype s → Prop) (ht : separated (block P s) t) :
    separated (block Q s) t := by
  let u := fun i => ∃ h : s i, t ⟨i,h⟩
  have hu : separated P u := by
    intro x y h
    constructor
    · rintro ⟨hx,tx⟩
      have hy := (hs x y h).mp hx
      exact ⟨hy,(ht ⟨x,hx⟩ ⟨y,hy⟩ h).mp tx⟩
    · rintro ⟨hy,ty⟩
      have hx := (hs x y h).mpr hy
      exact ⟨hx,(ht ⟨x,hx⟩ ⟨y,hy⟩ h).mpr ty⟩
  intro i j h
  have eq := hq u hu i.val j.val h
  constructor
  · intro tx
    obtain ⟨_,ty⟩ := eq.mp ⟨i.property,tx⟩
    exact ty
  · intro ty
    obtain ⟨_,tx⟩ := eq.mpr ⟨j.property,ty⟩
    exact tx

private theorem block_mem [DecidablePred s] (hs : separated P s) (hq : Q ∈ constrained P) :
    block Q s ∈ constrained (block P s) := by
  refine ⟨⟨block_symm hq.1.1 s,?_⟩,fun i => hq.2.1 i.val,block_sep hs hq.2.2⟩
  rw [← block_mul hs,← block_mul (hq.2.2 s hs)]
  exact congrArg (fun X => block X s) hq.1.2

private theorem off_eq {i j : ι} (hs : separated P s) (h : ¬(s i ↔ s j))
    (X : constrained P) : X.val i j = 0 := by
  by_contra nz
  exact h (X.property.2.2 s hs i j nz)

private theorem block_dim [DecidablePred s] (hs : separated P s) :
    finrank ℝ (constrained P) ≤ finrank ℝ (constrained (block P s)) +
      finrank ℝ (constrained (block P (fun i => ¬s i))) := by
  let A := constrained (block P s)
  let B := constrained (block P (fun i => ¬s i))
  let f : constrained P →ₗ[ℝ] A × B := {
    toFun := fun X => (⟨_,block_mem hs X.property⟩,⟨_,block_mem (complement hs) X.property⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    ext i j
    by_cases hi : s i <;> by_cases hj : s j
    · exact congrArg (fun Z : A × B => Z.1.val ⟨i,hi⟩ ⟨j,hj⟩) h
    · have e : ¬(s i ↔ s j) := fun a => hj (a.mp hi)
      exact (off_eq hs e X).trans (off_eq hs e Y).symm
    · have e : ¬(s i ↔ s j) := fun a => hi (a.mpr hj)
      exact (off_eq hs e X).trans (off_eq hs e Y).symm
    · exact congrArg (fun Z : A × B => Z.2.val ⟨i,hi⟩ ⟨j,hj⟩) h
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod] at d
  exact d

private theorem block_rank [DecidablePred s] (hs : separated P s) (idemp : P*P=P) :
    P.rank = (block P s).rank + (block P (fun i => ¬ s i)).rank := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add,rank_trace P idemp,rank_trace _ (block_idemp hs idemp),
    rank_trace _ (block_idemp (complement hs) idemp)]
  exact (Fintype.sum_subtype_add_sum_subtype s (fun k => P k k)).symm

private theorem g_add {a b u v : ℕ} (ha : u ≤ a) (hb : v ≤ b) :
    g a u + g b v ≤ g (a+b) (u+v) := by
  unfold g
  have e : u-1+(v-1) ≤ u+v-1 := by omega
  apply le_trans _ (Nat.mul_le_mul_right _ e)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

private theorem by_size (N : ℕ) :
    ∀ {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ), Fintype.card ι = N →
      P.transpose = P → P*P=P → finrank ℝ (constrained P) ≤ g (Fintype.card ι) P.rank := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro ι inst P card symm idemp
    by_cases c : connected P
    · exact connected_dim P symm idemp c
    unfold connected at c
    push Not at c
    obtain ⟨s,hs,i,j,hi,hj⟩ := c
    have l := Fintype.card_subtype_lt (p:=s) hj
    have r := Fintype.card_subtype_lt (p:=fun i => ¬s i) (x:=i) (not_not.mpr hi)
    have dl := ih _ (l.trans_eq card) (block P s) rfl (block_symm symm s) (block_idemp hs idemp)
    have dr := ih _ (r.trans_eq card) (block P (fun i => ¬s i)) rfl (block_symm symm _)
      (block_idemp (complement hs) idemp)
    apply le_trans (block_dim hs)
    apply le_trans (Nat.add_le_add dl dr)
    have eq : Fintype.card ι = Fintype.card (Subtype s) + Fintype.card {i // ¬s i} := by
      rw [Fintype.card_subtype_compl]
      exact (Nat.add_sub_of_le l.le).symm
    rw [eq,block_rank hs idemp]
    exact g_add (rank_le_card_height _) (rank_le_card_height _)

/-- Fixed diagonal, idempotence, symmetry and the component partition leave
at most `(r-1)(n-r-1)` tangent directions, using truncated subtraction. -/
theorem constrained_dim (P : Matrix ι ι ℝ) (symm : P.transpose = P) (idemp : P*P=P) :
    finrank ℝ (constrained P) ≤ g (Fintype.card ι) P.rank :=
  by_size _ P rfl symm idemp

end
end MatrixCompletion.Nonadaptive.BorDimension
