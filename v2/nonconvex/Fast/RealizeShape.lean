import Fast.ExpansionKernel
import Fast.CoeffPack

/-!
# Ordered forests and adjoints

The matrix convention stores both arms of a node in outward order.
The semantic forest records multiplication order by reflecting *all*
levels on the right. Reflection permutes the arities, preserving all
degree and high-arity data in the trace estimates.
-/

noncomputable section
namespace Fast.Coefficients.Shape
open TraceGraph

@[simp] theorem append_nil (s : Shape) : s.append nil = s := by
  induction s <;> simp_all [append]

theorem append_assoc (s t v : Shape) : (s.append t).append v = s.append (t.append v) := by
  induction s <;> simp_all [append]

theorem arities_reverse (s : Shape) : s.reverse.arities.Perm s.arities := by
  induction s with
  | nil => exact .refl _
  | cons c r _ hr =>
    simp only [reverse,arities_append,arities,List.append_nil]
    exact List.perm_append_comm.trans ((List.Perm.refl _).append hr)

def mirror : Shape → Shape
  | .nil => .nil
  | .cons c r => r.mirror.append (.cons c.mirror .nil)

@[simp] theorem roots_mirror (s : Shape) : s.mirror.roots = s.roots := by
  induction s with
  | nil => rfl
  | cons c r _ hr => simp [mirror,roots,hr]

theorem mirror_append (s t : Shape) : (s.append t).mirror = t.mirror.append s.mirror := by
  induction s <;> simp_all [append,mirror,append_assoc]

@[simp] theorem mirror_mirror (s : Shape) : s.mirror.mirror = s := by
  induction s with
  | nil => rfl
  | cons c r hc hr =>
    rw [mirror,mirror_append,hr,mirror,hc]
    rfl

theorem arities_mirror (s : Shape) : s.mirror.arities.Perm s.arities := by
  induction s with
  | nil => exact .refl _
  | cons c r hc hr =>
    simp only [mirror,arities_append,arities,List.append_nil,roots_mirror]
    exact List.perm_append_comm.trans ((hc.cons _).append hr)

mutual
  def realTree : Tree → Shape
    | .node l r => .cons ((realSide l).append (realSide r).mirror) .nil
  def realSide : Side → Shape
    | .nil => .nil
    | .cons _ t r => (realTree t).append (realSide r)
end

def realFrame : List Tree → Shape
  | [] => .nil
  | t :: ts => (realTree t).append (realFrame ts)

mutual
  theorem tree_perm (t : Tree) :
      (realTree t).arities.Perm (tree t).arities ∧ (realTree t).roots = (tree t).roots := by
    cases t with
    | node l r =>
      obtain ⟨hl,hl'⟩ := side_perm l
      obtain ⟨hr,hr'⟩ := side_perm r
      simp only [realTree,tree,roots,arities,arities_append,List.append_nil,roots_append,
        roots_mirror,roots_reverse,hl',hr',and_true]
      exact (hl.append ((arities_mirror _).trans
        (hr.trans (arities_reverse _).symm))).cons _
  theorem side_perm (s : Side) :
      (realSide s).arities.Perm (side s).arities ∧ (realSide s).roots = (side s).roots := by
    cases s with
    | nil => exact ⟨.refl _,rfl⟩
    | cons _ t r =>
      obtain ⟨ht,ht'⟩ := tree_perm t
      obtain ⟨hr,hr'⟩ := side_perm r
      simp only [realSide,side,arities_append,roots_append,ht',hr',and_true]
      exact ht.append hr
end

theorem frame_perm (ts : List Tree) :
    (realFrame ts).arities.Perm (frame ts).arities ∧ (realFrame ts).roots = (frame ts).roots := by
  induction ts with
  | nil => exact ⟨.refl _,rfl⟩
  | cons t ts h =>
    simp only [realFrame,frame,arities_append,roots_append,(tree_perm t).2,h.2,and_true]
    exact (tree_perm t).1.append h.1

theorem perm_heavy {s t : Shape} (h : s.arities.Perm t.arities) :
    Gain.heavy s.q = Gain.heavy t.q := by
  rw [heavy_eq,heavy_eq]
  exact (h.map _).sum_eq

theorem realTree_degree (t : Tree) : (realTree t).degree = (tree t).degree :=
  (tree_perm t).1.length_eq

theorem realFrame_degree (ts : List Tree) : (realFrame ts).degree = (frame ts).degree :=
  (frame_perm ts).1.length_eq

theorem realTree_heavy (t : Tree) : Gain.heavy (realTree t).q = Gain.heavy (tree t).q :=
  perm_heavy (tree_perm t).1

theorem realFrame_heavy (ts : List Tree) : Gain.heavy (realFrame ts).q = Gain.heavy (frame ts).q :=
  perm_heavy (frame_perm ts).1

theorem pack_perm {q : ℕ} {u v : Fin q → Shape}
    (h : ∀ i, (u i).arities.Perm (v i).arities) :
    (pack u).arities.Perm (pack v).arities := by
  induction q with
  | zero => simp [arities_pack]
  | succ q ih =>
    have ht := ih (u := Fin.tail u) (v := Fin.tail v) (fun i => h i.succ)
    rw [arities_pack,arities_pack] at ht ⊢
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons]
    exact (h 0).append ht

theorem node_perm {q : ℕ} {u v : Fin q → Shape}
    (hu : ∀ i, (u i).roots = 1) (hv : ∀ i, (v i).roots = 1)
    (h : ∀ i, (u i).arities.Perm (v i).arities) :
    (node u).arities.Perm (node v).arities := by
  simp only [node,arities,pack_roots hu,pack_roots hv,List.append_nil]
  exact (pack_perm h).cons _

theorem reflected_node_perm {q : ℕ} {u : Fin q → Shape}
    (hu : ∀ i, (u i).roots = 1) (a : Fin q → Bool) :
    (node (fun i => if a i then (u i).mirror else u i)).arities.Perm (node u).arities := by
  apply node_perm _ hu
  · intro i
    cases a i <;> simp [arities_mirror]
  · intro i
    cases a i <;> simp [hu]

end Fast.Coefficients.Shape

namespace Fast.Expansion
open Coefficients
open scoped Classical Matrix InnerProductSpace

variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

abbrev Node.semantic (t : Node 𝕜 E) := Shape.realTree t.shape

abbrev semanticFrame (ts : List (Node 𝕜 E)) := Shape.realFrame (ts.map Node.shape)

@[simp] theorem semanticFrame_cons (t : Node 𝕜 E) (ts : List (Node 𝕜 E)) :
    semanticFrame (t :: ts) = t.semantic.append (semanticFrame ts) := rfl

@[simp] theorem semanticFrame_nil : semanticFrame (𝕜 := 𝕜) (E := E) [] = .nil := rfl

@[simp] theorem semanticFrame_append (ts vs : List (Node 𝕜 E)) :
    semanticFrame (ts ++ vs) = (semanticFrame ts).append (semanticFrame vs) := by
  induction ts <;> simp_all [Shape.append_assoc,Shape.append]

@[simp] theorem semanticFrame_roots (ts : List (Node 𝕜 E)) :
    (semanticFrame ts).roots = ts.length :=
  (Shape.frame_perm _).2.trans ((Shape.frame_counts _).2.1.trans (List.length_map ..))

@[simp] theorem Node.semantic_roots (t : Node 𝕜 E) : t.semantic.roots = 1 :=
  (Shape.tree_perm _).2.trans (Shape.tree_counts _).2.1

theorem semanticFrame_packList (ts : List (Node 𝕜 E)) :
    semanticFrame ts = Shape.packList (ts.map Node.semantic) := by
  induction ts <;> simp_all [Shape.packList]

theorem semanticFrame_pack {q : ℕ} (b : Fin q → Node 𝕜 E) :
    semanticFrame (List.ofFn b) = Shape.pack (fun i => (b i).semantic) := by
  rw [semanticFrame_packList,List.map_ofFn]
  rfl

variable [FiniteDimensional 𝕜 E]

/-- Relocate an adjoint into the syntax by swapping the two arms and
taking the adjoint of their central connector. -/
def Node.dual : Node 𝕜 E → Node 𝕜 E
  | .node l d r => .node r (Path.dual d) l

@[simp] theorem Node.semantic_dual (t : Node 𝕜 E) : t.dual.semantic = t.semantic.mirror := by
  cases t
  simp [Node.semantic,Node.dual,Node.shape,Shape.realTree,Shape.mirror,Shape.mirror_append,
    Shape.append]

@[simp] theorem Slot.dual_kernel (u : X → E) (d : Slot 𝕜 E) :
    (Path.dual d).kernel u = (d.kernel u)ᴴ := by
  ext i j
  change ⟪u i, LinearMap.adjoint d.op (u j)⟫_𝕜 = star ⟪u j,d.op (u i)⟫_𝕜
  rw [LinearMap.adjoint_inner_right, ← starRingEnd_apply, inner_conj_symm]

variable [Fintype X]

@[simp] theorem Node.inner_dual (u : X → E) (t : Node 𝕜 E) (ξ : Mask X) :
    t.dual.inner u ξ = (t.inner u ξ)ᴴ := by
  cases t
  simp [Node.dual,Node.inner,Matrix.mul_assoc]

@[simp] theorem Node.mat_dual (u : X → E) (t : Node 𝕜 E) (ξ : Mask X) :
    t.dual.mat u ξ = (t.mat u ξ)ᴴ := by
  ext i j
  simp [Node.mat,masked,scale,ξ.symm j i,mul_comm]

end Fast.Expansion
