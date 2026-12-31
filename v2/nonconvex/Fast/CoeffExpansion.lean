import Fast.CoeffPack

/-!
# Exact ordered expansion of a truncated comparison recurrence

The power test and the update are arbitrary continuous multilinear
maps and a linear operator. Terms are indexed by the plane shape
alone. Each node uses the Taylor map at its own time and arity.
The initial value is the sole nonzero term at the initial boundary.
-/

open Finset
noncomputable section
namespace Fast.Coefficients

variable {q d K : ℕ}
    {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Shape

/-- Test a forest by applying a q-linear map to its q component trees. -/
def test (f : A[×q]→L[ℝ] Y) (v : Shape → A) (s : Shape) : Y :=
  if h : s.components.length = q then
    f fun i => v (s.components.get (Fin.cast h.symm i))
  else 0

theorem test_pack (f : A[×q]→L[ℝ] Y) (v : Shape → A) {w : Fin q → Shape}
    (hw : ∀ i, (w i).roots = 1) :
    test f v (pack w) = f (fun i => v (w i)) := by
  unfold test
  rw [dif_pos ((components_length _).trans (pack_roots hw))]
  congr 1
  funext i
  simp [List.get_eq_getElem,components_pack hw]

theorem coefficient {X : Fin K → A} {v : Shape → A}
    (hX : ∀ i : Fin K, X i = ∑ s ∈ forests 1 (i.val+1), v s)
    (f : A[×q]→L[ℝ] Y) (hd : d ≤ K) :
    Comparison.coefficient f X d = ∑ s ∈ forests q d, test f v s := by
  have hfold : Comparison.coefficient f X d =
      ∑ w ∈ words K q d, f (fun i => v (w i)) := by
    unfold words Comparison.coefficient
    rw [sum_biUnion (fun _ _ _ _ hv => choices_disjoint hv)]
    refine sum_congr rfl fun u _ => ?_
    simp_rw [hX]
    exact f.map_sum_finset (α := fun _ => Shape) (fun _ => v)
      (fun i => forests 1 ((u i).val+1))
  rw [hfold]
  refine sum_bij (fun w _ => pack w) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hr,he⟩ := (mem_words hd).mp hw
    exact mem_forests.mpr ⟨(pack_degree w).trans he,pack_roots hr⟩
  · intro w hw z hz
    exact pack_inj ((mem_words hd).mp hw).1 ((mem_words hd).mp hz).1
  · intro s hs
    obtain ⟨he,hr⟩ := mem_forests.mp hs
    obtain ⟨w,hw,hp⟩ := unpack hr
    exact ⟨w,(mem_words hd).mpr ⟨hw,by rw [← pack_degree,hp,he]⟩,hp⟩
  · intro w hw
    exact (test_pack f v ((mem_words hd).mp hw).1).symm

/-- The homogeneous order is uniquely determined by the number of
components, including the empty forest for the constant term. -/
theorem composed {X : Fin K → A} {v : Shape → A}
    (hX : ∀ i : Fin K, X i = ∑ s ∈ forests 1 (i.val+1), v s)
    (Q : ∀ q, A[×q]→L[ℝ] Y) (hd : d ≤ K) :
    Comparison.composed Q X d = ∑ s ∈ all d, test (Q s.roots) v s := by
  have hmap (s : Shape) (hs : s ∈ all d) : s.roots ∈ range (K+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (s.roots_le.trans ((mem_all.mp hs).le.trans hd)))
  rw [Comparison.composed, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun q _ => ?_
  rw [coefficient hX (Q q) hd]
  refine sum_congr rfl fun s hs => ?_
  have he := (mem_filter.mp hs).2
  subst q
  rfl

def leaf : Shape := cons nil nil

@[simp] theorem leaf_degree : leaf.degree = 1 := rfl
@[simp] theorem leaf_roots : leaf.roots = 1 := rfl

theorem sum_root {D : Type*} [AddCommMonoid D] (f : Shape → D) (d : ℕ) :
    (∑ s ∈ forests 1 (d+1), f s) = ∑ s ∈ all d, f (cons s nil) := by
  symm
  refine sum_bij (fun u _ => cons u nil) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    simp [mem_all.mp hu, roots]
  · intro u hu v hv he
    exact (Shape.cons.inj he).1
  · intro s hs
    obtain ⟨he,hr⟩ := mem_forests.mp hs
    obtain ⟨c,rfl⟩ := roots_one.mp hr
    exact ⟨c,mem_all.mpr (by simpa using he),rfl⟩

end Shape

/-- A deterministic recurrence. L includes the scalar factor and the
single sampled operator. The Taylor maps Q may depend on the stage. -/
structure Recurrence (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] where
  initial : A
  L : ℕ → A →ₗ[ℝ] A
  Q : ℕ → ∀ q : ℕ, A[×q]→L[ℝ] A

namespace Recurrence

variable (R : Recurrence A)

structure Valid (X : ℕ → Fin K → A) : Prop where
  start : ∀ i : Fin K, X 0 i = if i.val = 0 then R.initial else 0
  step : ∀ k (i : Fin K), X (k+1) i =
    R.L k (Comparison.composed (R.Q k) (X k) i.val)

/-- Tree evaluation. Only single-root shapes occur as inputs in the
coefficient formula. The sibling argument is ignored at a root. -/
def eval : ℕ → Shape → A
  | 0, s => if s = Shape.leaf then R.initial else 0
  | _+1, .nil => 0
  | k+1, .cons c _ => R.L k (Shape.test (R.Q k c.roots) (eval k) c)

@[simp] theorem eval_start (s : Shape) :
    R.eval 0 s = if s = Shape.leaf then R.initial else 0 := by rw [eval]

theorem eval_node (k : ℕ) (w : Fin q → Shape) (hw : ∀ i, (w i).roots = 1) :
    R.eval (k+1) (Shape.node w) = R.L k (R.Q k q (fun i => R.eval k (w i))) := by
  rw [Shape.node,eval,Shape.pack_roots hw,Shape.test_pack _ _ hw]

variable {R} {X : ℕ → Fin K → A}

/-- A retained degree never needs a child of higher degree, so no
coefficient discarded by an earlier truncation contributes. -/
theorem Valid.tree (h : R.Valid X) (k : ℕ) (i : Fin K) :
    X k i = ∑ s ∈ Shape.forests 1 (i.val+1), R.eval k s := by
  induction k generalizing i with
  | zero =>
    rw [h.start]
    simp only [eval_start, sum_ite_eq', Shape.mem_forests,
      Shape.leaf_degree, Shape.leaf_roots, and_true]
    simp
  | succ k ih =>
    rw [h.step, Shape.composed ih _ (Nat.le_of_lt i.isLt), map_sum, Shape.sum_root]
    apply sum_congr rfl
    intro s _
    rw [eval]

/-- This includes the power tests with the same observed mask used
in the linear updates and in the final frame map. -/
theorem Valid.frame (h : R.Valid X) (k : ℕ) (f : A[×q]→L[ℝ] Y) (hd : d ≤ K) :
    Comparison.coefficient f (X k) d =
      ∑ s ∈ Shape.forests q d, Shape.test f (R.eval k) s :=
  Shape.coefficient (h.tree k) f hd

end Recurrence
end Fast.Coefficients
