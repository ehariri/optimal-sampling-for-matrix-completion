import Fast.TraceGraph
import Fast.Gain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Plane forests underlying the comparison coefficients

A forest is either empty or a root with a forest of children, followed by
a forest of siblings. Its balanced parenthesis word has exactly two bits
per vertex. In particular no extra vertex is needed to count forests.
The arities are the actual child counts in preorder. Erasing the active
slots of the trace syntax preserves their total high-arity contribution.
-/

open Finset
namespace Fast.Coefficients
open TraceGraph

inductive Shape where
  | nil
  | cons (children siblings : Shape)
deriving DecidableEq, Repr

namespace Shape

def roots : Shape → ℕ
  | .nil => 0
  | .cons _ r => r.roots + 1

def arities : Shape → List ℕ
  | .nil => []
  | .cons c r => c.roots :: (c.arities ++ r.arities)

def degree (u : Shape) : ℕ := u.arities.length

def q (u : Shape) : Fin u.degree → ℕ := u.arities.get

@[simp] theorem degree_nil : degree nil = 0 := rfl

@[simp] theorem degree_cons (c r : Shape) :
    degree (cons c r) = c.degree + r.degree + 1 := by
  simp [degree, arities]

theorem sum_arities (u : Shape) : u.arities.sum + u.roots = u.degree := by
  induction u with
  | nil => rfl
  | cons c r hc hr =>
    simp only [arities, List.sum_cons, List.sum_append, roots, degree_cons]
    omega

theorem sum_q (u : Shape) : (∑ i, u.q i) + u.roots = u.degree := by
  rw [← List.sum_ofFn, q, List.ofFn_get, sum_arities]

theorem sum_q_le (u : Shape) : ∑ i, u.q i ≤ Fintype.card (Fin u.degree) := by
  rw [Fintype.card_fin]
  have := u.sum_q
  omega

theorem heavy_eq (u : Shape) : Gain.heavy u.q = (u.arities.map high).sum := by
  change ∑ i, (high ∘ u.arities.get) i = _
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

@[simp] theorem heavy_nil : Gain.heavy nil.q = 0 := by rw [heavy_eq]; rfl

@[simp] theorem heavy_cons (c r : Shape) :
    Gain.heavy (cons c r).q = high c.roots + Gain.heavy c.q + Gain.heavy r.q := by
  simp [heavy_eq, arities, add_assoc]

/-! ## Counting with a decoder -/

def word : Shape → List Bool
  | .nil => []
  | .cons c r => true :: (c.word ++ false :: r.word)

theorem length_word (u : Shape) : u.word.length = 2*u.degree := by
  induction u with
  | nil => rfl
  | cons c r hc hr =>
    simp only [word, List.length_cons, List.length_append, hc, hr, degree_cons]
    omega

/-- Parse until a closing parenthesis, leaving that bit on the input. -/
def read : ℕ → List Bool → Shape × List Bool
  | 0, w => (.nil,w)
  | m+1, true :: w =>
    let a := read m w
    let b := read m a.2.tail
    (.cons a.1 b.1,b.2)
  | _+1, w => (.nil,w)

theorem read_word (u : Shape) (tail : List Bool) (m : ℕ) (hm : u.degree < m) :
    read m (u.word ++ false :: tail) = (u,false :: tail) := by
  induction u generalizing m tail with
  | nil => cases m with
    | zero => omega
    | succ m => rfl
  | cons c r hc hr =>
    cases m with
    | zero => omega
    | succ m =>
      rw [degree_cons] at hm
      simp only [word, List.cons_append, List.append_assoc, read,
        hc (r.word ++ false :: tail) m (by omega), List.tail_cons, hr tail m (by omega)]

private theorem as_word {w : List Bool} {m : ℕ} (h : w.length = m) :
    ∃ f : Fin m → Bool, List.ofFn f = w := by
  subst m
  exact ⟨w.get, List.ofFn_get _⟩

/-- All forests of degree d, with repetitions and malformed outputs removed. -/
def all (d : ℕ) : Finset Shape :=
  ((univ : Finset (Fin (2*d) → Bool)).image
    (fun f => (read (d+1) (List.ofFn f ++ [false])).1)).filter (fun u => u.degree = d)

@[simp] theorem mem_all {u : Shape} {d : ℕ} : u ∈ all d ↔ u.degree = d := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨f,hf⟩ := as_word (u.length_word.trans (congrArg (2 * ·) h))
  exact mem_image.mpr ⟨f, mem_univ _, by rw [hf, read_word u [] _ (by omega)]⟩

theorem card_all (d : ℕ) : (all d).card ≤ 4^d := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  exact le_rfl

/-- The same bound includes a prescribed number of roots, in particular
a tree with one root. -/
theorem card_le (s : Finset Shape) {d : ℕ} (h : ∀ u ∈ s, u.degree = d) :
    s.card ≤ 4^d :=
  (card_le_card (show s ⊆ all d from fun u hu => mem_all.mpr (h u hu))).trans (card_all d)

/-! ## Erasing the active slots -/

def append : Shape → Shape → Shape
  | .nil, t => t
  | .cons c r, t => .cons c (r.append t)

def reverse : Shape → Shape
  | .nil => .nil
  | .cons c r => r.reverse.append (.cons c .nil)

@[simp] theorem degree_append (s t : Shape) : (s.append t).degree = s.degree+t.degree := by
  induction s with
  | nil => simp [append]
  | cons c r _ hr => simp [append,hr]; omega

@[simp] theorem roots_append (s t : Shape) : (s.append t).roots = s.roots+t.roots := by
  induction s with
  | nil => simp [append,roots]
  | cons c r _ hr => simp [append,roots,hr]; omega

@[simp] theorem heavy_append (s t : Shape) :
    Gain.heavy (s.append t).q = Gain.heavy s.q + Gain.heavy t.q := by
  induction s with
  | nil => simp [append,-degree_nil]
  | cons c r _ hr => simp [append,hr,add_assoc]

@[simp] theorem degree_reverse (s : Shape) : s.reverse.degree = s.degree := by
  induction s with
  | nil => rfl
  | cons c r _ hr => simp [reverse,hr]; omega

@[simp] theorem roots_reverse (s : Shape) : s.reverse.roots = s.roots := by
  induction s with
  | nil => rfl
  | cons c r _ hr => simp [reverse,hr,roots]

@[simp] theorem heavy_reverse (s : Shape) : Gain.heavy s.reverse.q = Gain.heavy s.q := by
  induction s with
  | nil => rfl
  | cons c r _ hr => simp [reverse,hr,-degree_nil]; omega

mutual
  def tree : Tree → Shape
    | .node l r => .cons ((side l).append (side r).reverse) .nil
  def side : Side → Shape
    | .nil => .nil
    | .cons _ t r => (tree t).append (side r)
end

def frame : List Tree → Shape
  | [] => .nil
  | t :: ts => (tree t).append (frame ts)

mutual
  theorem tree_counts (t : Tree) :
      (tree t).degree = t.counts.d ∧ (tree t).roots = 1 ∧
      Gain.heavy (tree t).q = t.counts.H := by
    cases t with
    | node l r =>
      obtain ⟨ld,lq,lh⟩ := side_counts l
      obtain ⟨rd,rq,rh⟩ := side_counts r
      simp [tree, Tree.counts, -degree_nil, roots, ld, lq, lh, rd, rq, rh, add_assoc]; rfl
  theorem side_counts (r : Side) :
      (side r).degree = r.counts.d ∧ (side r).roots = r.counts.q ∧
      Gain.heavy (side r).q = r.counts.H := by
    cases r with
    | nil => simp [side, Side.counts,-degree_nil, roots]; rfl
    | cons b t r =>
      obtain ⟨td,tq,th⟩ := tree_counts t
      obtain ⟨rd,rq,rh⟩ := side_counts r
      simp [side, Side.counts, td, tq, th, rd, rq, rh, add_comm]
end

theorem frame_counts (ts : List Tree) :
    (frame ts).degree = (forest ts).masks ∧ (frame ts).roots = ts.length ∧
    Gain.heavy (frame ts).q = (forest ts).H := by
  induction ts with
  | nil => simp [frame, forest,-degree_nil, Arm.nil, roots]; rfl
  | cons t ts ih =>
    obtain ⟨td,tq,th⟩ := tree_counts t
    obtain ⟨rd,rq,rh⟩ := ih
    simp [frame, forest, Arm.child, td, tq, th, rd, rq, rh,
      Compiled.deg, Compiled.high_eq, add_comm]

end Shape

/-- The cardinality requirements for a single moment with a weight
at each vertex. The denominator is k^(1/40) for trees, one for frames. -/
structure TraceSize (u : Shape) (k t : ℕ) (G : Graph) : Prop where
  matching : k * Gain.heavy u.q ≤ 2 * G.Q
  extra : t = 1 ∨ (t = k ∧ k ≤ G.Q)
  lower : 2*k*u.degree ≤ G.s
  upper : G.s ≤ 2*(2*k*u.degree)

theorem tree_size (x : Tree) {k : ℕ} (hk : 0 < k) :
    TraceSize (Shape.tree x) k k (treeTrace x k) := by
  obtain ⟨_,_,hs,_,hQ⟩ := treeTrace_spec x hk
  obtain ⟨hd,_,hH⟩ := Shape.tree_counts x
  rw [mul_assoc 2] at hQ
  constructor
  · rw [hH]; omega
  · by_cases hk' : 2 ≤ k
    · rw [if_pos hk'] at hQ; exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (by omega)
  · rw [hd,hs]
  · rw [hd,hs]; omega

theorem frame_size (ts : List Tree) (cs : List Center) (hd : 0 < (Shape.frame ts).degree) :
    TraceSize (Shape.frame ts) cs.length 1 (frameTrace ts cs) := by
  obtain ⟨_,_,hs,hQ⟩ := frameTrace_spec ts cs
  obtain ⟨he,_,hH⟩ := Shape.frame_counts ts
  rw [mul_assoc 2] at hQ
  constructor
  · rw [hH]; omega
  · exact Or.inl rfl
  · rw [he,hs]; omega
  · rw [he] at hd ⊢
    have h := Nat.mul_le_mul_left (2*cs.length) hd
    rw [Nat.mul_one] at h
    have : cs.count .mark ≤ cs.length := List.count_le_length
    omega

end Fast.Coefficients
