import Fast.Layout
import Fast.GroupedMoment
import Fast.PinnedCycle
import Fast.Gain

/-!
# Centered Bernoulli trace sums on the expanded graph

Vertex 0 covers three uses of a fixed symbol. For a plain trace it is
a dummy with a fixed label. In a pinned trace all centers have this symbol.
An extra sampled diagonal is an edge incident to it. The extra power of h
for each pinned center is recorded before row normalization.
-/
noncomputable section
namespace Fast.NestedTrace
open Finset TraceGraph
open scoped Classical

def base : ℝ := 48 * (2 * Real.exp 1)^2

theorem factor_one : 1 ≤ 2 * Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

theorem base_one : 1 ≤ base := by
  unfold base
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ factor_one)

variable {𝕜 H L I X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] [Fintype X] [Fintype Y]
  [Fintype L] [Fintype I] [DecidableEq I]
  {G : Graph} {b m : ℕ} {P : L → Module.End 𝕜 H} {p h θ N : ℝ}

local notation "Z" => X ⊕ Y
local notation "g" => Fintype.card (X ⊕ Y)
local notation "Word" => List (Cycle.Visit 𝕜 H (X ⊕ Y) L)

theorem deterministic (d : Layout G X Y) (hg : G.n ≤ 2 * G.s)
    (Hfam : Cycle.Family P h) (hd : (Module.finrank 𝕜 H : ℝ) ≤ N*h)
    (l : L) (D : Z → Set L) (w : Word)
    (hw : w.length = G.n + m) (cover : ∀ z, z ≠ d.pin → z ∈ Cycle.support w)
    (R : Setoid (X ⊕ Y)) :
    ‖MaskAverage.tagged (PinnedCycle.assignments d.pin l D) Setoid.ker
       (Cycle.coefficient P w) R‖ ≤
      (N * h^m * ((2 * Real.exp 1)^2)^G.s) * h^(g + 1 - Patterns.classes R) := by
  have hu : 1 ≤ Patterns.classes R := by
    letI : Nonempty (Quotient R) := ⟨Quotient.mk R d.pin⟩
    exact Nat.card_pos
  have hu' := Patterns.classes_le R
  have he : Patterns.classes R - 1 ≤ 2 * G.s := by have := d.symbols; omega
  have hl : 1 + (w.length - (Patterns.classes R - 1)) =
      m + (g + 1 - Patterns.classes R) := by have := d.symbols; omega
  have hx := Hfam.nonneg
  refine (PinnedCycle.trace_pattern Hfam d.pin l D w cover R).trans ?_
  calc
    _ ≤ (2 * Real.exp 1)^(2*G.s) *
        (N*h * h^(w.length - (Patterns.classes R - 1))) :=
      mul_le_mul (pow_le_pow_right₀ factor_one he)
        (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity) (by positivity)
    _ = (2 * Real.exp 1)^(2*G.s) * N *
        h^(1 + (w.length - (Patterns.classes R - 1))) := by
        rw [pow_add, pow_one]; ring
    _ = _ := by rw [hl, pow_add, pow_mul]; ring

/-- Random polynomial for one choice of all cross orientations and diagonal marks. -/
def value (d : Layout G X Y) (P : L → Module.End 𝕜 H) (p : ℝ)
    (l : L) (D : Z → Set L) (w : Word) (f : (Z → L) → Fin G.s → I)
    (Ω : Finset I) : 𝕜 :=
  ∑ a ∈ PinnedCycle.assignments d.pin l D,
    MaskAverage.word p (f a) Ω • Cycle.coefficient P w a

/-- The physical entry labeling f need only encode both endpoints exactly.
This includes an edge from the current diagonal symbol to the fixed label. -/
theorem trace (d : Layout G X Y) (good : G.Good b) (hb : b ≤ 1)
    (hs : 0 < G.s) (hg : G.n ≤ 2 * G.s)
    (Hfam : Cycle.Family P h) (hN : 0 ≤ N) (hd : (Module.finrank 𝕜 H : ℝ) ≤ N*h)
    (l : L) (D : Z → Set L) (w : Word)
    (hw : w.length = G.n + m) (cover : ∀ z, z ≠ d.pin → z ∈ Cycle.support w)
    (f : (Z → L) → Fin G.s → I)
    (hentry : ∀ a ∈ PinnedCycle.assignments d.pin l D, ∀ i j,
      f a i = f a j ↔ a (.inl (d.row i)) = a (.inl (d.row j)) ∧
        a (.inr (d.col i)) = a (.inr (d.col j)))
    (hp : 0 < p) (hp' : p ≤ 1) (hθ : 0 ≤ θ) (hle : θ ≤ 1)
    (hsmall : 4 * (G.s : ℝ) * (h/p) ≤ θ^2) :
    ‖∑ Ω, MaskAverage.weight p Ω • value d P p l D w f Ω‖ * (Gain.gain G.Q : ℝ) ≤
      N * h^m * (base * θ)^G.s := by
  let S := PinnedCycle.assignments d.pin l D
  let C := N * h^m * ((2 * Real.exp 1)^2)^G.s
  have hx := Hfam.nonneg
  have hker (a) (ha : a ∈ S) :
      Setoid.ker (f a) = MaskAverage.edgeKernel d.row d.col (Setoid.ker a) := by
    apply Setoid.ext
    intro i j
    simpa only [MaskAverage.edgeKernel_iff, Setoid.ker_def] using hentry a ha i j

  have hmass (a) (ha : a ∈ S) :
      Patterns.classes (Setoid.ker a) + Fintype.card (Fin G.s) ≤ (univ.image (f a)).card + g + 1 := by
    rw [Fintype.card_fin]
    exact (d.excess good a (f a) (fun i j => (hentry a ha i j).mp)).trans (Nat.add_le_add_left hb _)
  have hh := GroupedMoment.grouped (d.inj_row good) (d.inj_col good) (d.simple good)
    (by rw [Fintype.card_fin]; exact hs) (by rw [d.symbols, Fintype.card_fin]; omega)
    S f (Cycle.coefficient P w) Setoid.ker hker hp hp' hx (show 0 ≤ C by unfold C; positivity)
    hθ hle (by rw [Fintype.card_fin]; exact hsmall) hmass
    (fun R _ _ => deterministic d hg Hfam hd l D w hw cover R)
  rw [Graph.chosen_card, Fintype.card_fin] at hh
  refine hh.trans_eq ?_
  unfold C base
  rw [mul_assoc (N * h ^ m), ← mul_pow]
  congr 2
  ring

end Fast.NestedTrace
