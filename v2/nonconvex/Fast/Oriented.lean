import Fast.NestedTrace
import Fast.ExpansionSum

/-!
# Summing the two orientations of a sampled entry

A coloring assigns one side of the dilation to each symbol. The colors
are deterministic restrictions on the label sets. An edge with two
equal colors contributes zero. For every other coloring we order each
edge once, using the same physical entry for the two transposed copies.
-/
noncomputable section
namespace Fast.Oriented
open Finset TraceGraph Expansion
open scoped Classical

variable {n : ℕ} {𝕜 H L I J : Type} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

abbrev Label (n : ℕ) := Fin n ⊕ Fin n
abbrev Entry (n : ℕ) := Fin n × Fin n

def side : Label n → Bool := Sum.elim (fun _ => true) (fun _ => false)
def idx : Label n → Fin n := Sum.elim id id

theorem eq_idx {x y : Label n} (he : side x = side y) :
    idx x = idx y ↔ x = y := by
  cases x <;> cases y <;> simp_all [side,idx]

def cross (p : ℝ) (Ω : Finset (Entry n)) : Mask (Label n) where
  val x y := if side x = side y then 0 else
    if side x then MaskAverage.xi p Ω (idx x, idx y)
    else MaskAverage.xi p Ω (idx y, idx x)
  symm x y := by cases x <;> cases y <;> simp [side]

def reindex (e : I ≃ J) : Cycle.Visit 𝕜 H I L → Cycle.Visit 𝕜 H J L
  | .free i D h => .free (e i) D h
  | .pin x D h => .pin x D h

omit [FiniteDimensional 𝕜 H] in
theorem supported [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (w : List (Cycle.Visit 𝕜 H I L)) (i : I) (hi : i ∈ Cycle.support w) :
    e i ∈ Cycle.support (w.map (reindex e)) := by
  induction w with
  | nil => simp [Cycle.support] at hi
  | cons v w ih =>
    cases v with
    | pin => exact ih hi
    | free =>
      simp only [Cycle.support, mem_insert] at hi; rcases hi with rfl|h
      · simp [Cycle.support,reindex]
      · simp [Cycle.support,reindex,ih h]

omit [FiniteDimensional 𝕜 H] in
theorem reindex_coeff (P : L → Module.End 𝕜 H) (e : I ≃ J)
    (w : List (Cycle.Visit 𝕜 H I L)) (a : I → L) :
    Cycle.coefficient P (w.map (reindex e)) (a ∘ e.symm) =
      Cycle.coefficient P w a := by
  unfold Cycle.coefficient
  rw [List.map_map]
  have h : Cycle.factor P (a ∘ e.symm) ∘ reindex e = Cycle.factor P a := by
    funext v
    cases v <;> simp [Cycle.factor,reindex]
  rw [h]

variable {G : Graph} {b m : ℕ} {P : Label n → Module.End 𝕜 H} {p h θ N : ℝ}
abbrev V (G : Graph) := Fin (G.n + 1)
def left (g : G.Good b) (i : Fin G.s) : V G := ⟨_, Nat.lt_succ_of_le (g.edge_bound i).1⟩
def right (g : G.Good b) (i : Fin G.s) : V G := ⟨_, Nat.lt_succ_of_le (g.edge_bound i).2⟩
abbrev R (B : V G → Bool) := {z // B z = true}
abbrev C (B : V G → Bool) := {z // ¬B z = true}
abbrev order (B : V G → Bool) : (R B ⊕ C B) ≃ V G :=
  Equiv.sumCompl (fun z => B z = true)


theorem choose_pair (g : G.Good b) (B : V G → Bool) (i : Fin G.s)
    (hne : B (left g i) ≠ B (right g i)) :
    ∃ x : R B, ∃ y : C B, (x.val = left g i ∧ y.val = right g i) ∨
      (x.val = right g i ∧ y.val = left g i) := by
  by_cases h1 : B (left g i) = true
  · exact ⟨⟨_, h1⟩, ⟨_, fun h2 => hne (h1.trans h2.symm)⟩, .inl ⟨rfl,rfl⟩⟩
  · have h2 : B (right g i) = true := by cases he : B (right g i) <;> simp_all
    exact ⟨⟨_,h2⟩,⟨_,h1⟩, .inr ⟨rfl,rfl⟩⟩

local notation "W" => List (Cycle.Visit 𝕜 H (V G) (Label n))

def fiber (g : G.Good b) (P : Label n → Module.End 𝕜 H) (p : ℝ)
    (l : Label n) (w : W) (B : V G → Bool) (Ω : Finset (Entry n)) : 𝕜 :=
  ∑ a ∈ (univ.filter fun a : V G → Label n => a 0 = l) with side ∘ a = B,
    (∏ i : Fin G.s, (cross p Ω).val (a (left g i)) (a (right g i))) • Cycle.coefficient P w a

omit [FiniteDimensional 𝕜 H] in
theorem invalid (g : G.Good b) (P : Label n → Module.End 𝕜 H) (p : ℝ)
    (l : Label n) (w : W) (B : V G → Bool) (i : Fin G.s)
    (he : B (left g i) = B (right g i)) (Ω : Finset (Entry n)) :
    fiber g P p l w B Ω = 0 := by
  apply sum_eq_zero
  intro a ha
  have e := (mem_filter.mp ha).2
  rw [← e] at he
  simp only [Function.comp_apply] at he
  rw [prod_eq_zero (mem_univ i) (by simp [cross,he]),zero_smul]

theorem pinned [Fintype I] [Fintype L] {z : I} {l : L} {D : I → Set L} {a : I → L} :
    a ∈ PinnedCycle.assignments z l D ↔ a z = l ∧ ∀ i, a i ∈ D i := by
  simp [PinnedCycle.assignments]

set_option maxHeartbeats 1000000 in
theorem one (g : G.Good b) (hb : b ≤ 1) (hs : 0 < G.s) (hg : G.n ≤ 2 * G.s)
    (Hfam : Cycle.Family P h) (hN : 0 ≤ N) (hd : (Module.finrank 𝕜 H : ℝ) ≤ N*h)
    (l : Label n) (w : W)
    (hw : w.length = G.n + m) (cover : ∀ z, z ≠ 0 → z ∈ Cycle.support w)
    (hp : 0 < p) (hp' : p ≤ 1) (hθ : 0 ≤ θ) (hle : θ ≤ 1)
    (hsmall : 4 * (G.s : ℝ) * (h/p) ≤ θ^2) (B : V G → Bool) :
    ‖∑ Ω, MaskAverage.weight p Ω • fiber g P p l w B Ω‖ * (Gain.gain G.Q : ℝ) ≤
      N * h^m * (NestedTrace.base * θ)^G.s := by
  by_cases ok : ∀ i, B (left g i) ≠ B (right g i)
  case neg =>
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    have := Hfam.nonneg
    have := NestedTrace.base_one
    simp only [invalid g P p l w B i hi, smul_zero, sum_const_zero,norm_zero,zero_mul]
    have : 0 ≤ NestedTrace.base := by linarith
    positivity
  choose row col pair using fun i => choose_pair g B i (ok i)
  let d : Layout G (R B) (C B) := {
    ids := order B, row := row, col := col
    ends := fun i => by
      change (G.edge i).ends = {(row i).val.val, (col i).val.val}
      rcases pair i with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
      · rfl
      · exact pair_comm .. }
  let D (z : R B ⊕ C B) : Set (Label n) := { x | side x = B (order B z) }
  let f (a : (R B ⊕ C B) → Label n) (i : Fin G.s) : Entry n :=
    (idx (a (.inl (row i))), idx (a (.inr (col i))))
  have hentry (a) (ha : a ∈ PinnedCycle.assignments d.pin l D) (i j : Fin G.s) :
      f a i = f a j ↔ a (.inl (row i)) = a (.inl (row j)) ∧
        a (.inr (col i)) = a (.inr (col j)) := by
    have ht := (pinned.mp ha).2
    have hr (x : R B) : side (a (.inl x)) = true := (show side _ = B x.val from ht (.inl x)).trans x.property
    have hc (y : C B) : side (a (.inr y)) = false :=
      (show side _ = B y.val from ht (.inr y)).trans (Bool.eq_false_iff.mpr y.property)
    simp only [f, Prod.mk.injEq, eq_idx ((hr (row i)).trans (hr (row j)).symm),
        eq_idx ((hc (col i)).trans (hc (col j)).symm)]

  let v := w.map (reindex (order B).symm)
  have cv (z) (hz : z ≠ d.pin) : z ∈ Cycle.support v := by
    have hx : order B z ≠ 0 := fun h0 => hz ((order B).eq_symm_apply.mpr h0)
    simpa [v] using supported (order B).symm w _ (cover _ hx)
  have hv : v.length = G.n + m := by simpa [v] using hw
  have eq (Ω) : fiber g P p l w B Ω = NestedTrace.value d P p l D v f Ω := by
    unfold fiber NestedTrace.value
    refine sum_bij' (fun a _ => a ∘ order B) (fun a _ => a ∘ (order B).symm) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      refine pinned.mpr ⟨?_, fun z => congrFun he (order B z)⟩
      simpa [Layout.pin,d] using (mem_filter.mp ha).2
    · intro a ha
      obtain ⟨h0,he⟩ := pinned.mp ha
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h0⟩, ?_⟩
      funext z
      exact (show side (a _) = _ from he ((order B).symm z)).trans (congrArg B ((order B).apply_symm_apply z))
    · intro a _; ext; simp
    · intro a _; ext; simp
    · intro a ha
      have he := (mem_filter.mp ha).2
      have hr (x : R B) : side (a x.val) = true := (congrFun he x.val).trans x.property
      have hc (y : C B) : side (a y.val) = false :=
        (congrFun he y.val).trans (Bool.eq_false_iff.mpr y.property)
      have ec : Cycle.coefficient P v (a ∘ order B) = Cycle.coefficient P w a :=
        reindex_coeff P (order B).symm w a
      rw [ec]
      congr 1
      apply prod_congr rfl
      intro i _
      change _ = MaskAverage.xi p Ω (idx (a (row i).val), idx (a (col i).val))
      have h1 := hr (row i)
      have h2 := hc (col i)
      rcases pair i with ⟨e1,e2⟩|⟨e1,e2⟩ <;>
        rw [e1] at h1 <;> rw [e2] at h2 <;> simp [cross,h1,h2,e1,e2]
  simp_rw [eq]
  exact NestedTrace.trace d g hb hs hg Hfam hN hd l D v hv cv f hentry hp hp' hθ hle hsmall

def base : ℝ := 8 * NestedTrace.base

theorem base_one : 1 ≤ base :=
  one_le_mul_of_one_le_of_one_le (by norm_num) NestedTrace.base_one

theorem trace (g : G.Good b) (hb : b ≤ 1) (hs : 0 < G.s) (hg : G.n ≤ 2 * G.s)
    (Hfam : Cycle.Family P h) (hN : 0 ≤ N) (hd : (Module.finrank 𝕜 H : ℝ) ≤ N*h)
    (l : Label n) (w : W)
    (hw : w.length = G.n + m) (cover : ∀ z, z ≠ 0 → z ∈ Cycle.support w)
    (hp : 0 < p) (hp' : p ≤ 1) (hθ : 0 ≤ θ) (hle : θ ≤ 1)
    (hsmall : 4 * (G.s : ℝ) * (h/p) ≤ θ^2) :
    ‖∑ Ω : Finset (Entry n), MaskAverage.weight p Ω •
      ∑ a : V G → Label n, if a 0 = l then
        (∏ i : Fin G.s, (cross p Ω).val (a (left g i)) (a (right g i))) •
          Cycle.coefficient P w a else 0‖ * (Gain.gain G.Q : ℝ) ≤ N * h^m * (base * θ)^G.s := by
  have he (Ω : Finset (Entry n)) : (∑ a : V G → Label n, if a 0 = l then
        (∏ i : Fin G.s, (cross p Ω).val (a (left g i)) (a (right g i))) •
          Cycle.coefficient P w a else 0) =
      ∑ B, fiber g P p l w B Ω := by
    unfold fiber
    rw [sum_fiberwise _ (fun a => side ∘ a), sum_filter]
  simp_rw [he, Finset.smul_sum]
  rw [sum_comm]
  have hh := Hfam.nonneg
  have hy : 0 ≤ NestedTrace.base := le_trans zero_le_one NestedTrace.base_one
  let T := N * h^m * (NestedTrace.base * θ)^G.s
  calc
    _ ≤ (∑ B, ‖∑ Ω, MaskAverage.weight p Ω • fiber g P p l w B Ω‖) * (Gain.gain G.Q : ℝ) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _B : V G → Bool, T := by
      rw [sum_mul]
      exact sum_le_sum fun B _ => one g hb hs hg Hfam hN hd l w hw cover hp hp' hθ hle hsmall B
    _ = 2^(G.n+1) * T := by simp [V]
    _ ≤ 2^(3*G.s) * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (by unfold T; positivity)
    _ = _ := by unfold T base; rw [pow_mul, mul_assoc (8 : ℝ), mul_pow]; ring

end Fast.Oriented
