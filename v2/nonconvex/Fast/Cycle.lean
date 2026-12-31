import Fast.Coloring
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith

/-!
# The closed trace contraction

This file proves the two estimates of the cycle contraction lemma in the paper.
The Hilbert space is finite dimensional over either ℝ or ℂ.  A word is a list of
visits, each followed by its own possibly nonsymmetric contraction. Visits are
either pinned to a prescribed label or indexed by a free class. Equal classes
use the same label, with no restriction on crossing or nesting of visits.

The register argument adapts the one for rank-one frames in the earlier
`MatrixCompletion/CycleFrame.lean`. Here the operators can have arbitrary
rank. The one-register estimates use positivity directly, without choosing
matrix square roots. See `trace_restricted` and `trace_distinct` at the end.
-/

open Finset RCLike
open scoped Classical InnerProductSpace
noncomputable section
namespace Fast.Cycle

section Registers

variable {𝕜 E I X : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [Fintype X]

/-- Positivity, operator norm at most `h`, and an upper bound of the identity
on the sum in quadratic form. -/
structure Family (P : X → Module.End 𝕜 E) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  positive : ∀ x, (P x).IsPositive
  small : ∀ x v, ‖P x v‖ ≤ h * ‖v‖
  total : ∀ v, (∑ x, re ⟪v, P x v⟫_𝕜) ≤ ‖v‖^2

variable {P : X → Module.End 𝕜 E} {h : ℝ}

/-- A domain restriction is applied by replacing all other operators by zero. -/
def cut (P : X → Module.End 𝕜 E) (S : Set X) (x : X) : Module.End 𝕜 E :=
  if x ∈ S then P x else 0

theorem Family.cut (H : Family P h) (S : Set X) : Family (cut P S) h where
  nonneg := H.nonneg
  positive x := by
    unfold Fast.Cycle.cut
    split
    · exact H.positive _
    · exact LinearMap.isPositive_zero
  small x v := by
    unfold Fast.Cycle.cut
    split
    · exact H.small _ _
    · simpa using mul_nonneg H.nonneg (norm_nonneg v)
  total v := by
    refine (sum_le_sum fun x _ => ?_).trans (H.total v)
    by_cases hx : x ∈ S
    · simp [Fast.Cycle.cut, hx]
    · simpa [Fast.Cycle.cut, hx] using (H.positive x).re_inner_nonneg_right v

private theorem quad (H : Family P h) (x : X) (v : E) :
    re ⟪v, P x v⟫_𝕜 ≤ h * ‖v‖^2 := by
  refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (H.small x v) (norm_nonneg v)).trans_eq (by ring)

private theorem polar (H : Family P h) (x : X) (u v : E) :
    2 * re ⟪u, P x v⟫_𝕜 ≤ re ⟪u, P x u⟫_𝕜 + re ⟪v, P x v⟫_𝕜 := by
  have hh := (H.positive x).re_inner_nonneg_right (u - v)
  simp only [map_sub, inner_sub_left, inner_sub_right] at hh
  rw [← (H.positive x).isSymmetric v u, inner_re_symm (P x v) u] at hh
  linarith only [hh]

/-- `P² ≤ hP` in quadratic form. -/
private theorem square (H : Family P h) (x : X) (v : E) :
    ‖P x v‖^2 ≤ h * re ⟪v, P x v⟫_𝕜 := by
  rcases H.nonneg.eq_or_lt with hh | hh
  · rw [← hh, zero_mul]
    have hi := H.small x v
    rw [← hh, zero_mul] at hi
    rw [le_antisymm hi (norm_nonneg _)]
    norm_num
  have ht := polar H x (P x v) ((h : 𝕜) • v)
  rw [map_smul, inner_smul_real_right, smul_re, inner_self_eq_norm_sq,
      inner_smul_real_left, smul_re, inner_smul_real_right, smul_re] at ht
  apply (mul_le_mul_iff_right₀ hh).mp
  nlinarith only [ht, quad H x (P x v)]

/-- A register is closed by summing over labels. -/
private theorem collapse (H : Family P h) (v : X → E) :
    ‖∑ x, P x (v x)‖^2 ≤ ∑ x, re ⟪v x, P x (v x)⟫_𝕜 := by
  let u := ∑ x, P x (v x)
  have hu : (∑ x, re ⟪u, P x (v x)⟫_𝕜) = ‖u‖^2 := by
    rw [← map_sum, ← inner_sum]
    exact inner_self_eq_norm_sq u
  have hh := sum_le_sum (s := univ) fun x _ => polar H x u (v x)
  rw [← mul_sum, hu, sum_add_distrib] at hh
  change ‖u‖^2 ≤ _
  linarith only [hh, H.total u]

/-- `none` is the unoccupied state of a register. -/
private def mark (active : Prop) [Decidable active] (x : X) : Option X :=
  if active then some x else none

private theorem first_leg (H : Family P h) (old : Prop) [Decidable old]
    (f : Option X → E) :
    (∑ x, re ⟪f (mark old x), P x (f (mark old x))⟫_𝕜) ≤
      h^(if old then 1 else 0) * ∑ z, ‖f z‖^2 := by
  rw [Fintype.sum_option]
  by_cases ho : old
  · simp only [mark, if_pos ho, pow_one]
    refine (sum_le_sum fun x _ => quad H x (f (some x))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) H.nonneg
  · simp only [mark, if_neg ho, pow_zero, one_mul]
    exact (H.total _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

private theorem last_leg (H : Family P h) (later : Prop) [Decidable later]
    (v : X → E) :
    (∑ z : Option X, ‖∑ x, if mark later x = z then P x (v x) else 0‖^2) ≤
      h^(if later then 1 else 0) * ∑ x, re ⟪v x, P x (v x)⟫_𝕜 := by
  rw [Fintype.sum_option]
  by_cases hl : later
  · simp [mark, hl, mul_sum]
    exact sum_le_sum fun x _ => square H x (v x)
  · simpa [mark, hl] using collapse H v

variable [FiniteDimensional 𝕜 E]

private theorem adjoint_bound {D : Module.End 𝕜 E} (hd : ∀ u, ‖D u‖ ≤ ‖u‖) (u : E) :
    ‖LinearMap.adjoint D u‖ ≤ ‖u‖ := by
  let v := LinearMap.adjoint D u
  have hv : ‖v‖^2 ≤ ‖u‖ * ‖v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    change re ⟪LinearMap.adjoint D u, v⟫_𝕜 ≤ _
    rw [LinearMap.adjoint_inner_left]
    exact (re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hd _) (norm_nonneg u)))
  change ‖v‖ ≤ ‖u‖
  nlinarith only [hv, norm_nonneg u, sq_nonneg (‖u‖ - ‖v‖)]

/-- One step of the closed word, read from the left. -/
inductive Visit (𝕜 E I X : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] where
  | free (i : I) (D : Module.End 𝕜 E) (contract : ∀ v, ‖D v‖ ≤ ‖v‖)
  | pin (x : X) (D : Module.End 𝕜 E) (contract : ∀ v, ‖D v‖ ≤ ‖v‖)

local notation "Word" => List (Visit 𝕜 E I X)

/-- Free classes occurring in a word. -/
def support : Word → Finset I
  | [] => ∅
  | .free i _ _ :: w => insert i (support w)
  | .pin _ _ _ :: w => support w

/-- An operator followed by the prescribed contraction. -/
def factor (P : X → Module.End 𝕜 E) (a : I → X) :
    Visit 𝕜 E I X → Module.End 𝕜 E
  | .free i D _ => P (a i) * D
  | .pin x D _ => P x * D

/-- The coefficient of an assignment, before summing any labels. -/
def coefficient (P : X → Module.End 𝕜 E) (w : Word) (a : I → X) : 𝕜 :=
  LinearMap.trace 𝕜 E (w.map (factor P a)).prod

private abbrev Registers (I X : Type*) := I → Option X
private abbrev Assign (X : Type*) (S : Finset I) := ↥S → X

variable [Fintype I]
local notation "Regs" => Registers I X
local notation "Vec" => (Regs → E)

private def energy (f : Vec) := ∑ z, ‖f z‖^2

/-- Sum over new labels at the current register only. The adjoint accounts
for the contraction after this visit. -/
private def advance (i : I) (P : X → Module.End 𝕜 E) (D : Module.End 𝕜 E)
    (old later : Prop) [Decidable old] [Decidable later] (f : Vec) (z : Regs) : E :=
  LinearMap.adjoint D (∑ x, if mark later x = z i then
    P x (f (Function.update z i (mark old x))) else 0)

private theorem advance_energy (H : Family P h) (i : I)
    {D : Module.End 𝕜 E} (hd : ∀ v, ‖D v‖ ≤ ‖v‖)
    (old later : Prop) [Decidable old] [Decidable later] (f : Vec) :
    energy (advance i P D old later f) ≤
      h^((if old then 1 else 0) + (if later then 1 else 0)) * energy f := by
  let e := Equiv.piSplitAt i (fun _ => Option X)
  unfold energy
  rw [← e.symm.sum_comp, ← e.symm.sum_comp (fun z => ‖f z‖^2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
      sum_comm (f := fun a b => ‖f (e.symm (a,b))‖^2), mul_sum]
  apply sum_le_sum
  intro b _
  let v (y : Option X) := f (e.symm (y,b))
  have tag (y : Option X) : e.symm (y,b) i = y := by simp [e]
  have upd (y z : Option X) : Function.update (e.symm (y,b)) i z = e.symm (z,b) := by
    funext k
    by_cases hk : k = i <;> simp [hk, e, Equiv.piSplitAt, Function.update]
  simp only [advance, tag, upd]
  rw [pow_add, mul_comm (h^_), mul_assoc]
  have ht := (last_leg H later (fun x => v (mark old x))).trans
    (mul_le_mul_of_nonneg_left (first_leg H old v) (pow_nonneg H.nonneg _))
  exact (sum_le_sum fun y _ =>
    pow_le_pow_left₀ (norm_nonneg _) (adjoint_bound hd _) 2).trans ht

private def pinned (x : X) (P : X → Module.End 𝕜 E) (D : Module.End 𝕜 E)
    (f : Vec) (z : Regs) : E :=
  LinearMap.adjoint D (P x (f z))

private theorem pinned_energy (H : Family P h) (x : X)
    {D : Module.End 𝕜 E} (hd : ∀ v, ‖D v‖ ≤ ‖v‖) (f : Vec) :
    energy (pinned x P D f) ≤ h^2 * energy f := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((adjoint_bound hd _).trans (H.small x _)) 2

private def coord {S : Finset I} (y : Assign X S) (i : I) : Option X :=
  if hi : i ∈ S then some (y ⟨i, hi⟩) else none

private def boundary {S : Finset I} (R : Finset I) (y : Assign X S) : Regs :=
  fun i => if i ∈ R then coord y i else none

private def drop {i : I} {S : Finset I} (y : Assign X (insert i S)) : Assign X S :=
  fun k => y ⟨k, mem_insert_of_mem k.property⟩

omit [Fintype I] in
/-- Read one class from the assignment. If it does not recur, its label is
summed out. Otherwise its value is fixed by the suffix. -/
private theorem sum_head (i : I) (S : Finset I) (G : Assign X S → X → 𝕜) :
    (∑ y : Assign X (insert i S), G (drop y) (y ⟨i,mem_insert_self ..⟩)) =
    ∑ z : Assign X S, ∑ x, if mark (i ∈ S) x = coord z i then G z x else 0 := by
  by_cases hi : i ∈ S
  · have eq := insert_eq_of_mem hi
    simp only [mark, if_pos hi, coord, dif_pos hi, Option.some.injEq, sum_ite_eq',
      mem_univ, if_true]
    let bij : Assign X (insert i S) ≃ Assign X S := {
      toFun := drop
      invFun := fun z j => z ⟨j, by simpa only [eq] using j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact bij.sum_comp (fun z => G z (z ⟨i,hi⟩))
  · simp only [mark, if_neg hi, coord, dif_neg hi, if_true]
    let curry (T : Finset I) : Assign X T ≃ (∀ j ∈ T, X) :=
      ⟨fun y j hj => y ⟨j,hj⟩, fun y j => y j j.property, fun _ => rfl, fun _ => rfl⟩
    let e := (curry (insert i S)).trans ((insertPiProdEquiv (fun _ => X) hi).trans
      ((Equiv.prodComm ..).trans ((curry S).symm.prodCongr (Equiv.refl _))))
    rw [← Fintype.sum_prod_type (fun z : Assign X S × X => G z.1 z.2)]
    exact e.sum_comp (fun z => G z.1 z.2)

omit [Fintype I] [Fintype X] in
private theorem boundary_head {S R : Finset I} (i : I) (y : Assign X (insert i S)) :
    Function.update (boundary (insert i R) (drop y)) i
      (mark (i ∈ R) (y ⟨i, mem_insert_self ..⟩)) = boundary R y := by
  funext k
  by_cases hk : k = i
  · subst k; simp [boundary, mark, coord]
  · by_cases hs : k ∈ S <;> simp [boundary, coord, drop, hk, hs]

/-- Evaluate the remaining word at one assignment, with entries outside
the prescribed domains zeroed. -/
private def value (P : X → Module.End 𝕜 E) (S : I → Set X) (v : E) :
    (w : Word) → Assign X (support w) → E
  | [], _ => v
  | .pin x D _ :: w, y => P x (D (value P S v w y))
  | .free i D _ :: w, y =>
    cut P (S i) (y ⟨i, mem_insert_self ..⟩) (D (value P S v w (drop (i := i) y)))

/-- At the cut after visiting a set `R` of free classes, the suffix `w`
determines all occupied registers, i.e. the classes occurring on both sides.
Pair the propagated vector with the remainder, summing compatible assignments. -/
private def amplitude (P : X → Module.End 𝕜 E) (S : I → Set X)
    (v : E) (R : Finset I) (w : Word) (f : Vec) : 𝕜 :=
  ∑ y : Assign X (support w), ⟪f (boundary R y), value P S v w y⟫_𝕜

omit [Fintype I] in
private theorem amplitude_free (H : Family P h) (S : I → Set X)
    (v : E) (R : Finset I) (w : Word) (f : Vec) (i : I)
    (D : Module.End 𝕜 E) (hd : ∀ u, ‖D u‖ ≤ ‖u‖) :
    amplitude P S v R (.free i D hd :: w) f =
    amplitude P S v (insert i R) w
      (advance i (cut P (S i)) D (i ∈ R) (i ∈ support w) f) := by
  let A := cut P (S i)
  let G (z : Assign X (support w)) (x : X) :=
    ⟪A x (f (Function.update (boundary (insert i R) z) i (mark (i ∈ R) x))),
      D (value P S v w z)⟫_𝕜
  trans ∑ y : Assign X (insert i (support w)), G (drop y) (y ⟨i, mem_insert_self ..⟩)
  · unfold amplitude
    apply sum_congr rfl
    intro y _
    simp only [G, A, boundary_head, value]
    exact (((H.cut (S i)).positive _).isSymmetric _ _).symm
  rw [sum_head]
  unfold amplitude
  apply sum_congr rfl
  intro y _
  have addr : boundary (insert i R) y i = coord y i := if_pos (mem_insert_self ..)
  rw [advance, LinearMap.adjoint_inner_left, sum_inner]
  simp only [addr]
  apply sum_congr rfl
  intro x _
  by_cases ht : mark (i ∈ support w) x = coord y i <;> simp [ht, G, A]

omit [Fintype I] in
private theorem amplitude_pin (H : Family P h) (S : I → Set X)
    (v : E) (R : Finset I) (w : Word) (f : Vec) (x : X)
    (D : Module.End 𝕜 E) (hd : ∀ u, ‖D u‖ ≤ ‖u‖) :
    amplitude P S v R (.pin x D hd :: w) f =
    amplitude P S v R w (pinned x P D f) := by
  unfold amplitude
  apply sum_congr rfl
  intro y _
  simp only [value, pinned, LinearMap.adjoint_inner_left]
  exact ((H.positive x).isSymmetric _ _).symm

/-- Exponent in the squared norm. One unit is charged at each occupied end
of the active register, and two at a pin. -/
private def cost (R : Finset I) : Word → ℕ
  | [] => 0
  | .pin _ _ _ :: w => 2 + cost R w
  | .free i _ _ :: w =>
    ((if i ∈ R then 1 else 0) + (if i ∈ support w then 1 else 0)) + cost (insert i R) w

omit [FiniteDimensional 𝕜 E] [Fintype I] [Fintype X] in
private theorem cost_count (R : Finset I) (w : Word) :
    cost R w + (support w \ R).card + (support w).card = 2 * w.length := by
  induction w generalizing R with
  | nil => simp [cost, support]
  | cons a w ih =>
    cases a with
    | pin x D hd =>
      have := ih R
      simp only [cost, support, List.length_cons]
      omega
    | free i D hd =>
      let T := support w
      have eq : insert i T \ R =
          if i ∈ R then T \ insert i R else insert i (T \ insert i R) := by
        ext j
        by_cases hj : j = i <;> split_ifs <;> simp_all [mem_sdiff]
      have prev := ih (insert i R)
      change _ + (T \ insert i R).card + T.card = _ at prev
      change ((if i ∈ R then 1 else 0) + (if i ∈ T then 1 else 0) + _) +
        (insert i T \ R).card + (insert i T).card = _
      rw [eq]
      by_cases hr : i ∈ R <;> by_cases ht : i ∈ T <;> simp [hr, ht] at * <;> omega

private theorem amplitude_sq (H : Family P h) (S : I → Set X)
    (v : E) (hv : ‖v‖ = 1) (R : Finset I) (w : Word) (f : Vec) :
    ‖amplitude P S v R w f‖^2 ≤ h^(cost R w) * energy f := by
  induction w generalizing f R with
  | nil =>
    have empty (y : Assign X (∅ : Finset I)) :
        boundary R y = fun _ => none := by funext i; simp [boundary, coord]
    simp only [amplitude, support, cost, value, Fintype.sum_unique, empty, pow_zero, one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := 𝕜) (f (fun _ => none)) v) 2).trans ?_
    rw [hv, mul_one]
    exact single_le_sum (fun z _ => sq_nonneg ‖f z‖) (mem_univ _)
  | cons a w ih =>
    cases a with
    | free i D hd =>
      rw [amplitude_free H, cost, pow_add, mul_comm (h^_), mul_assoc]
      exact (ih _ _).trans (mul_le_mul_of_nonneg_left
        (advance_energy (H.cut (S i)) i hd _ _ f) (pow_nonneg H.nonneg _))
    | pin x D hd =>
      rw [amplitude_pin H, cost, pow_add, mul_comm (h^_), mul_assoc]
      exact (ih _ _).trans (mul_le_mul_of_nonneg_left
        (pinned_energy H x hd f) (pow_nonneg H.nonneg _))

omit [FiniteDimensional 𝕜 E] [Fintype X] in
private theorem value_prod (S : I → Set X) (v : E) (w : Word) (a : I → X) :
    value P S v w (fun j => a j.val) =
    if ∀ i ∈ support w, a i ∈ S i then (w.map (factor P a)).prod v else 0 := by
  induction w with
  | nil => simp [support, value]
  | cons b w ih =>
    cases b with
    | pin x D hd =>
      simp only [support, value, List.map_cons, List.prod_cons, factor,
        Module.End.mul_apply, ih]
      split <;> simp
    | free i D hd =>
      have hd' : drop (i := i) (S := support w) (fun j => a j.val) =
          fun j => a j.val := rfl
      simp only [support, value, List.map_cons, List.prod_cons, factor,
        Module.End.mul_apply, hd', ih, cut, forall_mem_insert]
      by_cases hi : a i ∈ S i
      · simp only [hi, if_true, true_and]
        split <;> simp
      · simp [hi]

/-- The summed diagonal entry along any unit vector is bounded by one
factor `h` for each pin and each visit after a class's first visit. -/
theorem diagonal_restricted (H : Family P h) (w : Word)
    (cover : support w = univ) (S : I → Set X) (v : E) (hv : ‖v‖ = 1) :
    ‖∑ a : I → X, if ∀ i, a i ∈ S i then ⟪v, (w.map (factor P a)).prod v⟫_𝕜 else 0‖ ≤
      h^(w.length - Fintype.card I) := by
  let e : (I → X) ≃ Assign X (support w) :=
    ⟨fun a j => a j.val, fun z j => z ⟨j, cover ▸ mem_univ j⟩,
      fun _ => rfl, fun _ => rfl⟩
  have count := cost_count (∅ : Finset I) w
  rw [cover, sdiff_empty, card_univ] at count
  have ex : cost ∅ w = (w.length - Fintype.card I) * 2 := by omega
  let f (z : Regs) := if z = (fun _ => none) then v else 0
  have hf : energy f = 1 := by
    simp [energy, f, hv, apply_ite norm]
  have bound := amplitude_sq H S v hv ∅ w f
  have eq : amplitude P S v ∅ w f =
      ∑ a : I → X, if ∀ i, a i ∈ S i then ⟪v, (w.map (factor P a)).prod v⟫_𝕜 else 0 := by
    unfold amplitude
    rw [← e.sum_comp]
    apply sum_congr rfl
    intro a _
    have addr : boundary ∅ (e a) = fun _ => none := by funext i; simp [boundary]
    rw [addr]
    simp only [f, if_true]
    rw [show e a = fun j : ↥(support w) => a j.val from rfl, value_prod]
    simp only [cover, mem_univ, forall_const]
    split <;> simp
  rw [eq, ex, pow_mul, hf, mul_one] at bound
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg H.nonneg _)).mp bound

/-- Cycle contraction, unrestricted coincidences. Domains are separate
for the free classes. Pins can repeat arbitrarily, including hits by a free
class unless excluded by its domain. -/
theorem trace_restricted (H : Family P h) (w : Word)
    (cover : support w = univ) (S : I → Set X) :
    ‖∑ a : I → X, if ∀ i, a i ∈ S i then coefficient P w a else 0‖ ≤
      (Module.finrank 𝕜 E : ℝ) * h^(w.length - Fintype.card I) := by
  let b := stdOrthonormalBasis 𝕜 E
  simp only [coefficient, LinearMap.trace_eq_sum_inner _ b, ite_sum_zero]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum fun j _ => diagonal_restricted H w cover S (b j)
    (b.norm_eq_one j)).trans_eq (by simp)

/-- Transfer the real-valued coloring argument to scalar coefficients over
either field. Test by the real linear functional `v ↦ re (conj z * v)` where
`z` is the desired sum. This introduces no extra factor for complex scalars. -/
theorem coloring {f : (I → X) → 𝕜} {B : ℝ} (S : I → Set X) (hB : 0 ≤ B)
    (bound : ∀ D : I → Set X, (∀ i, D i ⊆ S i) →
      ‖∑ a : I → X, if ∀ i, a i ∈ D i then f a else 0‖ ≤ B) :
    ‖∑ a : I → X, if Function.Injective a ∧ ∀ i, a i ∈ S i then f a else 0‖ ≤
      (2 * Real.exp 1) ^ Fintype.card I * B := by
  let z := ∑ a : I → X, if Function.Injective a ∧ ∀ i, a i ∈ S i then f a else 0
  let g (a : I → X) := re ((starRingEnd 𝕜) z * f a)
  have eval (p : (I → X) → Prop) [DecidablePred p] :
      (∑ a, if p a then g a else 0) =
        re ((starRingEnd 𝕜) z * ∑ a, if p a then f a else 0) := by
    rw [mul_sum, map_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : p a <;> simp [ha, g]
  have hr : ∀ D : I → Set X, (∀ i, D i ⊆ S i) →
      |Coloring.restricted g D| ≤ ‖z‖ * B := by
    intro D hD
    unfold Coloring.restricted
    rw [eval]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_left (bound D hD) (norm_nonneg z)
  have ht := Coloring.distinct_restricted_bound S (mul_nonneg (norm_nonneg z) hB) hr
  rw [eval] at ht
  change |re ((starRingEnd 𝕜) z * z)| ≤ _ at ht
  rw [RCLike.conj_mul, ← ofReal_pow, ofReal_re, abs_of_nonneg (sq_nonneg _), sq] at ht
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  exact ht.trans_eq (by ring)

/-- Cycle contraction with exact distinctness among the free classes.
Exclusions of pinned labels belong in the domains `S`. -/
theorem trace_distinct (H : Family P h) (w : Word)
    (cover : support w = univ) (S : I → Set X) :
    ‖∑ a : I → X, if Function.Injective a ∧ ∀ i, a i ∈ S i then
      coefficient P w a else 0‖ ≤
      (2 * Real.exp 1) ^ Fintype.card I *
      ((Module.finrank 𝕜 E : ℝ) * h^(w.length - Fintype.card I)) :=
  coloring S (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg H.nonneg _))
    (fun D _ => trace_restricted H w cover D)

end Registers

section Applications

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [Fintype X] {h : ℝ}

/-- Constructor using the Loewner order and operator norm in the paper. -/
theorem Family.of_order [FiniteDimensional 𝕜 E] {P : X → Module.End 𝕜 E}
    (hh : 0 ≤ h) (hpos : ∀ x, 0 ≤ P x) (htot : (∑ x, P x) ≤ 1)
    (hop : ∀ x, ‖LinearMap.toContinuousLinearMap (P x)‖ ≤ h) : Family P h where
  nonneg := hh
  positive x := (LinearMap.nonneg_iff_isPositive _).mp (hpos x)
  small x v := ((LinearMap.toContinuousLinearMap (P x)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hop x) (norm_nonneg v))
  total v := by
    have ht := ((LinearMap.le_def _ _).mp htot).re_inner_nonneg_right v
    simpa only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
      inner_sub_right, map_sub, inner_self_eq_norm_sq, inner_sum, map_sum, sub_nonneg] using ht

/-- Rank-one matrix `w w*`, viewed as a linear map. -/
def gram (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (w : E) : Module.End 𝕜 E :=
  (innerₛₗ 𝕜 w).smulRight w

/-- In particular the Bessel and leverage inequalities give the family
hypotheses for the rows of a true frame. -/
theorem Family.of_frame (w : X → E)
    (hh : 0 ≤ h) (lev : ∀ x, ‖w x‖^2 ≤ h)
    (bessel : ∀ v : E, (∑ x, ‖⟪w x, v⟫_𝕜‖^2) ≤ ‖v‖^2) :
    Family (fun x => gram 𝕜 (w x)) h where
  nonneg := hh
  positive x := by
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · change ⟪⟪w x,u⟫_𝕜 • w x,v⟫_𝕜 = ⟪u,⟪w x,v⟫_𝕜 • w x⟫_𝕜
      rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    · change 0 ≤ re ⟪⟪w x,u⟫_𝕜 • w x,u⟫_𝕜
      rw [inner_smul_left, RCLike.conj_mul, ← ofReal_pow, ofReal_re]
      exact sq_nonneg _
  small x v := by
    change ‖⟪w x,v⟫_𝕜 • w x‖ ≤ _
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_
    rw [mul_right_comm, ← sq]
    exact mul_le_mul_of_nonneg_right (lev x) (norm_nonneg _)
  total v := by
    refine (sum_le_sum fun x _ => ?_).trans (bessel v)
    change re ⟪v,⟪w x,v⟫_𝕜 • w x⟫_𝕜 ≤ _
    rw [inner_re_symm, inner_smul_left, RCLike.conj_mul, ← ofReal_pow, ofReal_re]

variable {I : Type*}
local notation "Word" => List (Visit 𝕜 E I X)

/-- The physical label used at a visit. -/
def Visit.label (a : I → X) : Visit 𝕜 E I X → X
  | .free i _ _ => a i
  | .pin x _ _ => x

/-- The contraction between the current and next label. -/
def Visit.after : Visit 𝕜 E I X → Module.End 𝕜 E
  | .free _ D _ => D
  | .pin _ D _ => D

/-- The next vertex in a path ending at label `y`. -/
def firstLabel (a : I → X) (y : X) : Word → X
  | [] => y
  | t :: _ => t.label a

/-- Product of the scalar edge coefficients of a path, with terminal vertex
`y`. To close a nonempty path set `y` equal to its first label. -/
def edgeProduct (u : X → E) (a : I → X) (y : X) : Word → 𝕜
  | [] => 1
  | t :: w =>
    ⟪u (t.label a), t.after (u (firstLabel a y w))⟫_𝕜 * edgeProduct u a y w

omit [Fintype X] in
private theorem factor_gram (u : X → E) (a : I → X) (t : Visit 𝕜 E I X) :
    factor (fun x => gram 𝕜 (u x)) a t = gram 𝕜 (u (t.label a)) * t.after := by
  cases t <;> rfl

omit [Fintype X] in
private theorem gram_product_apply (u : X → E) (a : I → X) (y : X) (w : Word) :
    (w.map (factor (fun x => gram 𝕜 (u x)) a)).prod (u y) =
      edgeProduct u a y w • u (firstLabel a y w) := by
  induction w with
  | nil => simp [edgeProduct, firstLabel]
  | cons t w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul,
        factor_gram, Module.End.mul_apply, edgeProduct, firstLabel]
    rw [mul_comm, mul_smul]
    rfl

omit [Fintype X] in
/-- The scalar cyclic product of the active slot entries equals the trace
coefficient used by `trace_restricted` and `trace_distinct`. No reality
assumption on the interspersed contractions is needed. -/
theorem coefficient_gram [FiniteDimensional 𝕜 E] (u : X → E) (a : I → X)
    (t : Visit 𝕜 E I X) (w : Word) :
    coefficient (fun x => gram 𝕜 (u x)) (t :: w) a =
      edgeProduct u a (t.label a) (t :: w) := by
  let v := u (t.label a)
  let W := (w.map (factor (fun x => gram 𝕜 (u x)) a)).prod
  rw [coefficient, List.map_cons, List.prod_cons, factor_gram, edgeProduct]
  change LinearMap.trace 𝕜 E
    (((innerₛₗ 𝕜 v).comp (t.after * W)).smulRight v) = _
  rw [LinearMap.trace_smulRight]
  change ⟪v, t.after (W v)⟫_𝕜 = _
  unfold W v
  rw [gram_product_apply, map_smul, inner_smul_right, mul_comm]

end Applications
end Fast.Cycle
