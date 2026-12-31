import MatrixCompletion.FrExponentTest

/-! # Independent rotations on components of the observation graph -/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m f : ℕ} {Δ B : ℝ}

private theorem merge {α : Type} (x y : Option α) :
    ∃ (g : Option α → Option α) (D : Finset α),
      g none = none ∧ g x = g y ∧ D.card ≤ 1 ∧ ∀ i ∉ D, g (some i) = some i := by
  rcases x with _|a
  · rcases y with _|b
    · exact ⟨id,∅,rfl,rfl,by simp,fun _ _ => rfl⟩
    refine ⟨fun z => if z = some b then none else z,{b},by simp,by simp,by simp,?_⟩
    simp
  refine ⟨fun z => if z = some a then y else z,{a},by simp,?_,by simp,?_⟩
  · by_cases e : y = some a <;> simp [e]
  simp; grind

/-- Each edge can remove at most one independent rotation, including
edges whose endpoints are anchors. -/
theorem colors {α β : Type} [Fintype α] (l r : β → Option α) (Ω : Finset β) :
    ∃ (c : Option α → Option α) (A : Finset α), c none = none ∧
      (∀ e ∈ Ω, c (l e) = c (r e)) ∧ (∀ i ∈ A, ∃ j, c (some j) = some i) ∧
      Fintype.card α ≤ A.card + Ω.card := by
  induction Ω using Finset.induction_on with
  | empty => exact ⟨id,univ,rfl,by simp,fun i _ => ⟨i,rfl⟩,by simp⟩
  | @insert e Ω out ih =>
    obtain ⟨c,A,h0,same,hit,size⟩ := ih
    obtain ⟨g,D,pin,eq,small,fixed⟩ := merge (c (l e)) (c (r e))
    refine ⟨g ∘ c,A \ D,by simp [h0,pin],?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact eq
      exact congrArg g (same a h)
    · intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨j,hj⟩ := hit _ a
      exact ⟨j,by simp [hj,fixed i b]⟩
    rw [card_insert_of_notMem out]
    have : A.card ≤ (A \ D).card + D.card := card_le_card_sdiff_add_card
    omega

variable (R : FrRotations f Δ B) (hn : 2 ≤ n) (hm : 2 ≤ m)

def closedShift (Ω : Sample n m) (y : Config R n m) : Prop :=
  ∀ e ∈ Ω, Option.elim (left hn m e.1) 0 y = Option.elim (right n hm e.2) 0 y

theorem neg_closed {Ω : Sample n m} {y : Config R n m}
    (h : closedShift R hn hm Ω y) : closedShift R hn hm Ω (-y) := by
  intro e he
  have H := h e he
  have ne (a : Option (V n m)) : a.elim 0 (-y) = -a.elim 0 y := by cases a <;> simp [Option.elim]
  rw [ne,ne,H]

theorem shift_collision {Ω : Sample n m} {x y z t : Config R n m}
    (hz : closedShift R hn hm Ω z) (ht : closedShift R hn hm Ω t)
    (same : key R x = key R y) (h : x + z = y + t) :
    reading R hn hm Ω x = reading R hn hm Ω y := by
  have a0 : R.a 0 = 1 := by
    have ne : R.a 0 ≠ 0 := norm_pos_iff.mp (by rw [R.norm]; norm_num)
    exact mul_left_cancel₀ ne (by rw [← R.mul,add_zero,mul_one])
  have shift (p) (u v : Config R n m) (hc : closedShift R hn hm Ω v) :
      sampleProj Ω (model hn hm p (label R (u+v))) =
        sampleProj Ω (model hn hm p (label R u)) := by
    have mult : label R (u+v) = label R u * label R v := funext fun _ => R.mul _ _
    rw [mult]
    apply preserve hn hm _ _ _ (fun _ => R.norm _)
    have eq (a : Option (V n m)) : factor (label R v) a = R.a (a.elim 0 v) := by
      cases a <;> simp [factor,Option.elim,label,a0]
    exact fun e he => (eq _).trans ((congrArg R.a (hc e he)).trans (eq _).symm)
  refine Prod.ext same ?_
  change sampleProj Ω (picture R hn hm x) = sampleProj Ω (picture R hn hm y)
  unfold picture
  rw [← shift _ x z hz,← shift _ y t ht,h,same]

theorem shifts (hd : 1 ≤ Δ) (Ω : Sample n m) :
    ∃ T : Finset (Config R n m), 2^(f*(Fintype.card (V n m)-Ω.card)) ≤ T.card ∧
      (∀ y ∈ T, ∀ j i, |(y j).val i| ≤ Δ) ∧ (∀ y ∈ T, closedShift R hn hm Ω y) := by
  obtain ⟨c,A,pin,eq,hit,count⟩ := colors (fun e : Entry n m => left hn m e.1)
    (fun e => right n hm e.2) Ω
  obtain ⟨U,size,tiny⟩ := R.short
  let F (z : ↥A → ↥U) (j : Option (V n m)) : R.Λ :=
    j.elim 0 fun i => if h : i ∈ A then (z ⟨i,h⟩).val else 0
  let Y (z : ↥A → ↥U) : Config R n m := fun j => F z (c (some j))
  have inj : Function.Injective Y := by
    intro z t e
    funext i
    obtain ⟨j,h⟩ := hit i i.property
    have g := congrFun e j
    apply Subtype.ext
    simpa [Y,h,F,Option.elim,i.property] using g
  refine ⟨univ.image Y,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
      pow_mul]
    exact (Nat.pow_le_pow_left size _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) size) (by omega))
  · intro y hy j i
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    unfold Y F
    cases c (some j) with
    | none => simpa [Option.elim] using (show 0 ≤ Δ by linarith)
    | some b =>
      by_cases h : b ∈ A
      · simpa [Option.elim,h] using tiny _ (z ⟨b,h⟩).property i
      simpa [Option.elim,h] using (show 0 ≤ Δ by linarith)
  intro y hy e he
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  have ext (j : Option (V n m)) : j.elim 0 (Y z) = F z (c j) := by
    cases j with
    | none => rw [pin]; rfl
    | some i => rfl
  rw [ext,ext,eq e he]

end
end MatrixCompletion.Nonadaptive.Frontier
