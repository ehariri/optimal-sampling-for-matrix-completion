import Fast.Cycle
import Fast.Patterns

/-!
# A cycle coefficient restricted to one exact pattern

An anchor symbol has a prescribed physical label. Quotienting the other
symbols by their exact equality pattern leaves one fewer free class than
the total class count. Every symbol in the anchor class becomes a pin,
even if the anchor itself is absent from the trace. Independent domain
restrictions become intersections inside each remaining class.
-/

noncomputable section
namespace Fast.PinnedCycle
open Finset
open scoped Classical

variable {Z L : Type*} {a : Z} {l : L} {R : Setoid Z}

/-- Free classes of the exact pattern after removing the anchor class. -/
abbrev Free (a : Z) (R : Setoid Z) := {q : Quotient R // q ≠ Quotient.mk R a}

theorem card_free [Fintype Z] (a : Z) (R : Setoid Z) :
    Fintype.card (Free a R) = Patterns.classes R - 1 := by
  have hs : Fintype.card {q : Quotient R // q = Quotient.mk R a} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨_, rfl⟩, fun q => Subtype.ext q.property⟩
  rw [Patterns.classes, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun q => q = Quotient.mk R a)).trans
    (by rw [hs])

/-- Physical assignments with one prescribed anchor. -/
def assignments [Fintype Z] [Fintype L] (a : Z) (l : L) (D : Z → Set L) :
    Finset (Z → L) :=
  univ.filter fun f => f a = l ∧ ∀ z, f z ∈ D z

/-- All symbols in a free class must accept its label. It must also
differ from the physical anchor label. -/
def domain (l : L) (D : Z → Set L) (q : Free a R) : Set L :=
  {x | x ≠ l ∧ ∀ z, Quotient.mk R z = q.val → x ∈ D z}

/-- Give a compatible assignment to the anchor class and all remaining classes. -/
def extend (l : L) (g : Free a R → L) (q : Quotient R) : L :=
  if h : q ≠ Quotient.mk R a then g ⟨q,h⟩ else l

/-- Lift an assignment of the free classes to the original symbols. -/
def expand (l : L) (g : Free a R → L) (z : Z) : L :=
  extend l g (Quotient.mk R z)

private theorem at_anchor (g : Free a R → L) :
    expand l g a = l := by simp [expand, extend]

private theorem at_class (g : Free a R → L) (q : Free a R) :
    expand l g q.val.out = g q := by
  rw [expand, Quotient.out_eq, extend, dif_pos q.property]

private theorem at_symbol (g : Free a R → L) (z : Z) (q : Free a R)
    (hz : Quotient.mk R z = q.val) : expand l g z = g q := by
  rw [expand, hz, extend, dif_pos q.property]

private theorem extend_injective {g : Free a R → L} (hg : Function.Injective g)
    (hne : ∀ q, g q ≠ l) : Function.Injective (extend l g) := by
  intro p q he
  unfold extend at he
  split_ifs at he with hp hq hq
  · exact congrArg Subtype.val (hg he)
  · exact (hne _ he).elim
  · exact (hne _ he.symm).elim
  · exact (not_not.mp hp).trans (not_not.mp hq).symm

private theorem expand_kernel {g : Free a R → L} (hg : Function.Injective g)
    (hne : ∀ q, g q ≠ l) : Setoid.ker (expand l g) = R := by
  apply Setoid.ext
  intro u v
  rw [Setoid.ker_def, expand, expand]
  exact (extend_injective hg hne).eq_iff.trans Quotient.eq

private theorem same_label {f : Z → L} (hf : Setoid.ker f = R) (u v : Z) :
    f u = f v ↔ Quotient.mk R u = Quotient.mk R v := by
  rw [Quotient.eq, ← hf, Setoid.ker_def]

/-- Use the canonical representative to restrict a physical assignment. -/
private def restrict (a : Z) (R : Setoid Z) (f : Z → L) (q : Free a R) : L :=
  f q.val.out

private theorem expand_restrict {f : Z → L} (fa : f a = l)
    (hf : Setoid.ker f = R) : expand l (restrict a R f) = f := by
  funext z
  rw [expand, extend]
  split
  · exact (same_label hf _ _).mpr (Quotient.out_eq _)
  · rename_i h
    rw [← fa]
    exact (same_label hf _ _).mpr (not_not.mp h).symm

private theorem restrict_injective {f : Z → L} (hf : Setoid.ker f = R) :
    Function.Injective (restrict a R f) := by
  intro p q he
  have eq := (same_label hf p.val.out q.val.out).mp he
  rw [Quotient.out_eq, Quotient.out_eq] at eq
  exact Subtype.ext eq

private theorem restrict_domain {D : Z → Set L} {f : Z → L} (fa : f a = l)
    (hf : Setoid.ker f = R) (hD : ∀ z, f z ∈ D z) (q : Free a R) :
    restrict a R f q ∈ domain l D q := by
  constructor
  · intro he
    apply q.property
    rw [← fa] at he
    exact (Quotient.out_eq _).symm.trans ((same_label hf _ _).mp he)
  · intro z hz
    rw [restrict, (same_label hf q.val.out z).mpr ((Quotient.out_eq _).trans hz.symm)]
    exact hD z

private theorem expand_domain {D : Z → Set L} (ha : ∀ z,
    Quotient.mk R z = Quotient.mk R a → l ∈ D z)
    {g : Free a R → L} (hg : ∀ q, g q ∈ domain l D q) (z : Z) :
    expand l g z ∈ D z := by
  rw [expand, extend]
  split
  · exact (hg _).2 z rfl
  · rename_i hz; exact ha z (not_not.mp hz)

section Reindex

variable [Fintype Z] [Fintype L] {D : Z → Set L}

/-- The sum on each exact pattern is bijective to the injective sum over
its free classes whenever all symbols in the anchor class accept the pin. -/
theorem sum_pattern {V : Type*} [AddCommMonoid V]
    (ha : ∀ z, Quotient.mk R z = Quotient.mk R a → l ∈ D z) (c : (Z → L) → V) :
    (∑ f ∈ assignments a l D with Setoid.ker f = R, c f) =
    ∑ g : Free a R → L, if Function.Injective g ∧ ∀ q, g q ∈ domain l D q
      then c (expand l g) else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun g _ => expand l g)
  · intro g h
    obtain ⟨hg, hD⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, at_anchor g, expand_domain ha hD⟩, expand_kernel hg fun q => (hD q).1⟩
  · intro g₁ _ g₂ _ he
    funext q
    exact (at_class g₁ q (l := l)).symm.trans
      ((congrFun he q.val.out).trans (at_class g₂ q))
  · intro f hf
    obtain ⟨hm, he⟩ := mem_filter.mp hf
    obtain ⟨fa, hD⟩ := (mem_filter.mp hm).2
    exact ⟨restrict a R f, mem_filter.mpr ⟨mem_univ _,
      restrict_injective he, restrict_domain fa he hD⟩, expand_restrict fa he⟩
  · intro g _
    rfl

private theorem empty_pattern (ha : ¬∀ z,
    Quotient.mk R z = Quotient.mk R a → l ∈ D z) :
    (assignments a l D).filter (fun f => Setoid.ker f = R) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hm, he⟩ := mem_filter.mp hf
  obtain ⟨fa, hD⟩ := (mem_filter.mp hm).2
  apply ha
  intro z hz
  rw [← fa, ← (same_label he z a).mpr hz]
  exact hD z

end Reindex

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Replace a free visit to an original symbol by its exact quotient class.
An original pin stays fixed. A visit to the anchor class becomes a pin. -/
def quotientVisit (a : Z) (l : L) (R : Setoid Z) :
    Cycle.Visit 𝕜 H Z L → Cycle.Visit 𝕜 H (Free a R) L
  | .free z T ht =>
    if hz : Quotient.mk R z ≠ Quotient.mk R a then
      .free ⟨Quotient.mk R z,hz⟩ T ht
    else .pin l T ht
  | .pin x T ht => .pin x T ht

private theorem factor_quotient (P : L → Module.End 𝕜 H) (g : Free a R → L)
    (t : Cycle.Visit 𝕜 H Z L) :
    Cycle.factor P g (quotientVisit a l R t) = Cycle.factor P (expand l g) t := by
  cases t with
  | pin => rfl
  | free z T ht =>
    change Cycle.factor P g (quotientVisit a l R (.free z T ht)) = P (expand l g z) * T
    rw [quotientVisit, expand, extend]
    split <;> rfl

theorem coefficient_quotient (P : L → Module.End 𝕜 H) (g : Free a R → L)
    (w : List (Cycle.Visit 𝕜 H Z L)) :
    Cycle.coefficient P (w.map (quotientVisit a l R)) g =
      Cycle.coefficient P w (expand l g) := by
  unfold Cycle.coefficient
  rw [List.map_map]
  have he : Cycle.factor P g ∘ quotientVisit a l R = Cycle.factor P (expand l g) :=
    funext (factor_quotient P g)
  rw [he]

private theorem visit_mem (l : L) (q : Free a R) (z : Z)
    (hz : Quotient.mk R z = q.val) (w : List (Cycle.Visit 𝕜 H Z L))
    (hm : z ∈ Cycle.support w) :
    q ∈ Cycle.support (w.map (quotientVisit a l R)) := by
  letI : DecidableEq (Free a R) := fun u v => Classical.propDecidable (u = v)
  induction w with
  | nil => simp [Cycle.support] at hm
  | cons t w ih =>
    cases t with
    | pin x T ht => exact ih hm
    | free y T ht =>
      rw [Cycle.support, mem_insert] at hm
      rw [List.map_cons, quotientVisit]
      split
      · rename_i hy
        rw [Cycle.support, mem_insert]
        rcases hm with he | hm
        · exact .inl (Subtype.ext (he ▸ hz.symm))
        · exact .inr (ih hm)
      · rename_i hy
        rw [Cycle.support]
        rcases hm with he | hm
        · exact (q.property (hz.symm.trans ((congrArg (Quotient.mk R) he).trans
            (not_not.mp hy)))).elim
        · exact ih hm

theorem support_quotient [Fintype Z] (a : Z) (l : L) (R : Setoid Z)
    (w : List (Cycle.Visit 𝕜 H Z L)) (cover : ∀ z, z ≠ a → z ∈ Cycle.support w) :
    Cycle.support (w.map (quotientVisit a l R)) = univ := by
  apply eq_univ_of_forall
  intro q
  have hq : q.val.out ≠ a := by
    intro he
    exact q.property ((Quotient.out_eq _).symm.trans (congrArg (Quotient.mk R) he))
  exact visit_mem l q q.val.out (Quotient.out_eq _) w (cover _ hq)

variable [Fintype Z] [Fintype L] [FiniteDimensional 𝕜 H]
    {P : L → Module.End 𝕜 H} {h : ℝ}

/-- Cycle coefficient summed over all physical labelings of a single
exact pattern. No nonemptiness assumption on the pattern is needed.
The anchor may be a separate, unvisited symbol. -/
theorem trace_pattern (Hfam : Cycle.Family P h) (a : Z) (l : L) (D : Z → Set L)
    (w : List (Cycle.Visit 𝕜 H Z L)) (cover : ∀ z, z ≠ a → z ∈ Cycle.support w)
    (R : Setoid Z) :
    ‖∑ f ∈ assignments a l D with Setoid.ker f = R, Cycle.coefficient P w f‖ ≤
      (2 * Real.exp 1)^(Patterns.classes R - 1) *
        ((Module.finrank 𝕜 H : ℝ) * h^(w.length - (Patterns.classes R - 1))) := by
  by_cases ha : ∀ z, Quotient.mk R z = Quotient.mk R a → l ∈ D z
  · have ht := Cycle.trace_distinct Hfam (w.map (quotientVisit a l R))
      (support_quotient a l R w cover) (domain l D)
    rw [sum_pattern ha]
    simp only [coefficient_quotient, List.length_map, card_free] at ht
    -- The two descriptions of the function type use different DecidableEq instances.
    convert ht using 5
  · rw [empty_pattern ha, sum_empty, norm_zero]
    have := Hfam.nonneg
    positivity

end Fast.PinnedCycle
