import Fast.Matching
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Fin

/-!
# Trace skeletons for the nested-mask estimate

Symbols are positive natural numbers, with `0` the unique anchor. A marked
mask occurrence belongs to the matching. An ordinary expansion is represented
by two outward paths, split at one active connector. This is equivalent to
cutting the inserted path at that connector and reading the suffix backwards.
It handles reversed products as well. The two ends of that connector are
already allocated, so it creates no symbol.

Each step introduces at most one new label. If a mask introduces a new label,
its physical edge is new too. This proves the excess bound for *every* labeling
without any side or multiplicity assumptions. Edges are undirected here.
-/
namespace Fast.TraceGraph
open Finset

structure Edge where
  x : ℕ
  y : ℕ
  take : Bool
deriving DecidableEq, Repr

def Edge.ends (e : Edge) : Finset ℕ := {e.x, e.y}

def Edge.code (L : ℕ → ℕ) (e : Edge) : Finset ℕ := {L e.x, L e.y}

def Edge.compatible (e f : Edge) : Prop :=
  ((e.take = true ∨ f.take = true) → e.ends ≠ f.ends) ∧
  (e.take = true → f.take = true → Disjoint e.ends f.ends)

structure Graph where
  n : ℕ
  edges : List Edge
deriving Repr

namespace Graph

def s (G : Graph) := G.edges.length
def Q (G : Graph) := (G.edges.filter Edge.take).length

def labels (G : Graph) (L : ℕ → ℕ) := (range (G.n + 1)).image L
def pairs (G : Graph) (L : ℕ → ℕ) := G.edges.toFinset.image (Edge.code L)

def free (G : Graph) (z : ℕ) : Prop :=
  0 < z ∧ ∀ e ∈ G.edges, e.take = true → z ∉ e.ends

structure Good (c : ℕ) (G : Graph) : Prop where
  bound : ∀ e ∈ G.edges, e.x ≤ G.n ∧ e.y ≤ G.n
  pos : ∀ e ∈ G.edges, e.take = true → 0 < e.x ∧ 0 < e.y ∧ e.x ≠ e.y
  compat : G.edges.Pairwise Edge.compatible
  budget : ∀ L, (G.labels L).card + G.s ≤ (G.pairs L).card + G.n + 1 + c

variable {G : Graph} {c x y : ℕ} {take : Bool}

def fresh (G : Graph) : Graph := ⟨G.n + 1, G.edges⟩

def grow (G : Graph) (x : ℕ) (take : Bool) : Graph :=
  ⟨G.n + 1, ⟨x, G.n+1, take⟩ :: G.edges⟩

@[simp] theorem grow_n (G : Graph) (x : ℕ) (b : Bool) :
    (G.grow x b).n = G.n+1 := rfl
@[simp] theorem grow_s (G : Graph) (x : ℕ) (b : Bool) :
    (G.grow x b).s = G.s+1 := rfl
@[simp] theorem grow_Q (G : Graph) (x : ℕ) (b : Bool) :
    (G.grow x b).Q = G.Q+b.toNat := by cases b <;> simp [Q, grow]
@[simp] theorem fresh_n (G : Graph) : G.fresh.n = G.n+1 := rfl
@[simp] theorem fresh_s (G : Graph) : G.fresh.s = G.s := rfl
@[simp] theorem fresh_Q (G : Graph) : G.fresh.Q = G.Q := rfl

theorem empty_good : Good 0 ⟨0, []⟩ := by
  constructor <;> simp [labels, pairs, s]

theorem Good.outside (h : Good c G) {e : Edge} (he : e ∈ G.edges)
    {z : ℕ} (hz : G.n < z) : z ∉ e.ends := by
  obtain ⟨ha,hb⟩ := h.bound _ he
  simp [Edge.ends]
  omega

theorem Good.fresh (h : Good c G) : Good c G.fresh := by
  refine ⟨?_,h.pos,h.compat,?_⟩
  · intro e he
    exact ⟨(h.bound e he).1.trans (Nat.le_succ _), (h.bound e he).2.trans (Nat.le_succ _)⟩
  · intro L
    have eq : G.fresh.labels L = insert (L (G.n+1)) (G.labels L) := by
      rw [labels, fresh_n, range_add_one, image_insert]; rfl
    rw [eq, fresh_s, fresh_n]
    change _ ≤ (G.pairs L).card + _ + 1 + c
    have := h.budget L
    have := card_insert_le (L (G.n+1)) (G.labels L)
    omega

theorem Good.grow (h : Good c G) (hx : x ≤ G.n)
    (ht : take = true → G.free x) : Good c (G.grow x take) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    rw [grow_n]
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨hx.trans (Nat.le_succ _), le_rfl⟩
    · exact ⟨(h.bound e he).1.trans (Nat.le_succ _), (h.bound e he).2.trans (Nat.le_succ _)⟩
  · intro e he hb
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨(ht hb).1, Nat.succ_pos _, Nat.ne_of_lt (by exact Nat.lt_succ_of_le hx)⟩
    · exact h.pos e he hb
  · apply List.pairwise_cons.mpr
    refine ⟨?_,h.compat⟩
    intro e he
    have hn := h.outside he (Nat.lt_succ_self _)
    constructor
    · exact fun _ eq => hn (eq ▸ (by simp [Edge.ends] : G.n+1 ∈ Edge.ends ⟨x,G.n+1,take⟩))
    · intro hb he'
      have hx' := (ht hb).2 e he he'
      simp [Edge.ends] at hx' hn ⊢
      grind
  · intro L
    have eq : (G.grow x take).labels L = insert (L (G.n+1)) (G.labels L) := by
      rw [labels, grow_n, range_add_one, image_insert]; rfl
    have ep : (G.grow x take).pairs L =
        insert ({L x, L (G.n+1)} : Finset ℕ) (G.pairs L) := by
      change (Edge.mk x (G.n+1) take :: G.edges).toFinset.image _ = _
      rw [List.toFinset_cons, image_insert]
      rfl
    rw [eq, ep, grow_s, grow_n]
    have hb := h.budget L
    by_cases hl : L (G.n+1) ∈ G.labels L
    · rw [insert_eq_of_mem hl]
      have := card_le_card (subset_insert ({L x, L (G.n+1)} : Finset ℕ) (G.pairs L))
      omega
    · have hp : ({L x, L (G.n+1)} : Finset ℕ) ∉ G.pairs L := by
        intro hmem
        obtain ⟨e,he,eq'⟩ := mem_image.mp hmem
        have hb' := h.bound e (List.mem_toFinset.mp he)
        have : L (G.n+1) ∈ Edge.code L e := by rw [eq']; simp
        apply hl
        simp only [Edge.code, mem_insert, mem_singleton] at this
        rcases this with hs|hs
        · exact mem_image.mpr ⟨e.x, mem_range.mpr (Nat.lt_succ_of_le hb'.1), hs.symm⟩
        · exact mem_image.mpr ⟨e.y, mem_range.mpr (Nat.lt_succ_of_le hb'.2), hs.symm⟩
      rw [card_insert_of_notMem hp, card_insert_of_notMem hl]
      omega

theorem free_grow (hf : G.free y) (hy : y ≤ G.n)
    (h : take = true → y ≠ x) : (G.grow x take).free y := by
  refine ⟨hf.1, ?_⟩
  intro e he hb
  rcases List.mem_cons.mp he with rfl | he
  · have := h hb
    simp [Edge.ends]
    omega
  · exact hf.2 e he hb

theorem Good.free_grow_false (h : Good c G) (x : ℕ) :
    (G.grow x false).free (G.n+1) := by
  refine ⟨Nat.succ_pos _,?_⟩
  intro e he hb
  rcases List.mem_cons.mp he with rfl | he
  · contradiction
  · exact h.outside he (Nat.lt_succ_self _)

theorem Good.free_fresh (h : Good c G) : G.fresh.free (G.n+1) :=
  ⟨Nat.succ_pos _, fun _ he _ => h.outside he (Nat.lt_succ_self _)⟩


/-- No more than one credit is needed, used only to close a trace cycle. -/
theorem Good.excess (h : Good c G) (L : ℕ → ℕ) :
    G.s ≤ (G.pairs L).card + (G.n - ((G.labels L).card - 1)) + c := by
  have := h.budget L
  have hz : 0 < (G.labels L).card := card_pos.mpr
    ⟨L 0, mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩
  omega

end Graph

open Graph

/- The build methods below are executable. The proof fields are induction
invariants for expansion at arbitrary endpoints, including a pinned endpoint.
The root edge of a Plan is already allocated. Each arm is processed from
its parent vertex towards the omitted connector. Every second mask on an
arm is selected; connectors do not change that parity. -/

structure Plan where
  run : ℕ → ℕ → Graph → Graph
  extra : ℕ
  inside : ℕ
  H : ℕ
  size : inside ≤ 2 * extra
  ok : ∀ {c G x y}, Good c G → x ≤ G.n → y ≤ G.n →
      let F := run x y G
      Good c F ∧ F.n = G.n + inside ∧ F.s = G.s + extra ∧
      4 * G.Q + H ≤ 4 * F.Q ∧ (∀ z ≤ G.n, G.free z → F.free z)

def Plan.degree (t : Plan) := t.extra + 1
def Plan.slots (t : Plan) := t.inside + 1

structure Arm where
  run : ℕ → Bool → Graph → Graph
  masks : ℕ
  symbols : ℕ
  H : ℕ
  arity : ℕ
  links : ℕ
  size : symbols + arity ≤ 2 * masks + links
  ok : ∀ {c G x} {b : Bool}, Good c G → x ≤ G.n → (b = true → G.free x) →
      let F := run x b G
      Good c F ∧ F.n = G.n + symbols ∧ F.s = G.s + masks ∧
      4 * G.Q + H ≤ 4 * F.Q ∧
      4 * G.Q + H + 2 * arity ≤ 4 * F.Q + (if b then 0 else 2) ∧
      ∀ z ≤ G.n, G.free z → (b = true → z ≠ x) → F.free z

def Arm.nil : Arm where
  run _ _ G := G
  masks := 0
  symbols := 0
  H := 0
  arity := 0
  links := 0
  size := by decide
  ok := by
    intro c G x b h _ _
    exact ⟨h,rfl,rfl,le_rfl,Nat.le_add_right _ _,fun _ _ hz _ => hz⟩

/-- An additional active slot, traversed without adding a mask edge. -/
def Arm.connector (r : Arm) : Arm where
  run _ b G := r.run (G.n+1) b G.fresh
  masks := r.masks
  symbols := r.symbols + 1
  H := r.H
  arity := r.arity
  links := r.links + 1
  size := by have := r.size; omega
  ok := by
    intro c G x b h _ _
    dsimp only
    obtain ⟨hh,hn,hs,hq,hb,hf⟩ := r.ok (x := G.n+1) (b := b) h.fresh le_rfl
      (fun _ => h.free_fresh)
    refine ⟨hh,?_,hs,hq,hb,?_⟩
    · rw [hn,fresh_n]; omega
    · intro z hz hf' _
      exact hf z (hz.trans (Nat.le_succ _)) hf' (fun _ => Nat.ne_of_lt (Nat.lt_succ_of_le hz))

/-- Allocate the child edge at x, expand its child, then continue from
the other endpoint. The child's internal symbols have fresh larger ids. -/
def Arm.child (t : Plan) (r : Arm) : Arm where
  run x b G := r.run (G.n+1) (!b) (t.run x (G.n+1) (G.grow x b))
  masks := t.degree + r.masks
  symbols := t.slots + r.symbols
  H := t.H + r.H
  arity := r.arity + 1
  links := r.links
  size := by
    have := t.size
    have := r.size
    unfold Plan.slots Plan.degree
    omega
  ok := by
    intro c G x b h hx ht
    dsimp only
    have hg := h.grow hx ht
    obtain ⟨htg,htn,hts,htq,htf⟩ := t.ok (x := x) (y := G.n+1) hg
      (hx.trans (Nat.le_succ _)) le_rfl
    rw [grow_n] at htn
    rw [grow_s] at hts
    rw [grow_Q] at htq
    have hav : (!b) = true → (t.run x (G.n+1) (G.grow x b)).free (G.n+1) := by
      intro hb
      apply htf _ le_rfl
      cases b
      · exact h.free_grow_false _
      · contradiction
    obtain ⟨hr,hn,hs,hq,hb,hf⟩ := r.ok (x := G.n+1) (b := !b) htg (by omega) hav
    refine ⟨hr,?_,?_,?_,?_,?_⟩
    · unfold Plan.slots; omega
    · unfold Plan.degree; omega
    · omega
    · cases b <;> simp at hb htq ⊢ <;> omega
    · intro z hz hfree hzx
      exact hf z (by omega) (htf z (hz.trans (Nat.le_succ _))
        (free_grow hfree hz hzx)) (fun _ => Nat.ne_of_lt (Nat.lt_succ_of_le hz))

def high (q : ℕ) := if 4 ≤ q then q else 0

/-- There is one distinguished active connector between the arms.
The link bound follows since each additional active slot is separated
from the distinguished one or from the preceding connector by a child. -/
def Plan.node (l r : Arm) (hlinks : l.links + r.links ≤ l.arity + r.arity) : Plan where
  run x y G := r.run y false (l.run x false G)
  extra := l.masks + r.masks
  inside := l.symbols + r.symbols
  H := high (l.arity+r.arity) + l.H + r.H
  size := by have := l.size; have := r.size; omega
  ok := by
    intro c G x y h hx hy
    dsimp only
    obtain ⟨hl,hln,hls,hlq,hlb,hlf⟩ := l.ok (b := false) h hx (by simp)
    obtain ⟨hr,hrn,hrs,hrq,hrb,hrf⟩ := r.ok (x := y) (b := false) hl (by omega) (by simp)
    refine ⟨hr,by omega,by omega,?_,?_⟩
    · simp only [Bool.false_eq_true, if_false] at hlb hrb
      unfold high
      split <;> omega
    · intro z hz hf'
      exact hrf z (by omega) (hlf z hz hf' (by simp)) (by simp)

def Plan.leaf := Plan.node .nil .nil (by decide)


/-! ## Ordered recursive syntax

A local word with q children has q+1 Boolean slots, at least one active.
Pick one active slot. To its left, a child has an optional connector
*before* it. To its right, read backwards, it has the same encoding.
Thus the two Side words encode exactly the original local choices with
a distinguished active slot. Reversing a product interchanges its arms
and reverses all child products.
-/

mutual
  inductive Tree where
    | node (left right : Side)
  inductive Side where
    | nil
    | cons (link : Bool) (t : Tree) (tail : Side)
end

def Arm.step (b : Bool) (t : Plan) (r : Arm) : Arm :=
  if b then (Arm.child t r).connector else Arm.child t r

/-- Intrinsic counts for a subtree, or their sums on a list of children. -/
structure Counts where
  d : ℕ
  v : ℕ
  H : ℕ
  q : ℕ
deriving Repr

mutual
  def Tree.counts : Tree → Counts
    | .node l r => ⟨l.counts.d+r.counts.d+1, l.counts.v+r.counts.v+1,
      high (l.counts.q+r.counts.q)+l.counts.H+r.counts.H,1⟩
  def Side.counts : Side → Counts
    | .nil => ⟨0,0,0,0⟩
    | .cons b t r => ⟨t.counts.d+r.counts.d, t.counts.v+r.counts.v+b.toNat,
      t.counts.H+r.counts.H,r.counts.q+1⟩
end

structure Compiled (w : Counts) where
  plan : Plan
  deg : plan.degree = w.d
  slots : plan.slots = w.v
  high_eq : plan.H = w.H

structure CompiledSide (w : Counts) where
  a : Arm
  count : a.links ≤ a.arity
  deg : a.masks = w.d
  slots : a.symbols = w.v
  high_eq : a.H = w.H
  q_eq : a.arity = w.q

def assemble {l r : Side} (p : CompiledSide l.counts) (q : CompiledSide r.counts)
    (rev : Bool) : Compiled (Tree.node l r).counts := by
  cases rev
  · refine ⟨Plan.node p.a q.a (Nat.add_le_add p.count q.count), ?_,?_,?_⟩
    · simp [Tree.counts, Plan.degree, Plan.node, p.deg, q.deg]
    · simp [Tree.counts, Plan.slots, Plan.node, p.slots, q.slots]
    · simp [Tree.counts, Plan.node, p.q_eq, q.q_eq, p.high_eq, q.high_eq]
  · refine ⟨Plan.node q.a p.a (Nat.add_le_add q.count p.count), ?_,?_,?_⟩
    · simp [Tree.counts, Plan.degree, Plan.node, p.deg, q.deg, Nat.add_comm]
    · simp [Tree.counts, Plan.slots, Plan.node, p.slots, q.slots, Nat.add_comm]
    · simp [Tree.counts, Plan.node, p.q_eq, q.q_eq, p.high_eq, q.high_eq,
        Nat.add_comm, Nat.add_left_comm]

def prepend {t : Tree} {r : Side} (b : Bool)
    (p : Compiled t.counts) (q : CompiledSide r.counts) :
    CompiledSide (Side.cons b t r).counts := by
  refine ⟨Arm.step b p.plan q.a, ?_,?_,?_,?_,?_⟩
  · have := q.count
    cases b <;> simp [Arm.step, Arm.connector, Arm.child] <;> omega
  all_goals cases b <;> simp [Side.counts, Arm.step, Arm.connector, Arm.child,
    p.deg,p.slots,p.high_eq,q.deg,q.slots,q.high_eq,q.q_eq]

mutual
  def Tree.compile (t : Tree) (rev : Bool) : Compiled t.counts :=
    match t with
    | .node l r => assemble (l.compile rev) (r.compile rev) rev
  def Side.compile (l : Side) (rev : Bool) : CompiledSide l.counts :=
    match l with
    | .nil => ⟨Arm.nil,le_rfl,rfl,rfl,rfl,rfl⟩
    | .cons b t r => prepend b (t.compile rev) (r.compile rev)
end

theorem Tree.size (t : Tree) : t.counts.v + 1 ≤ 2*t.counts.d := by
  let p := t.compile false
  rw [← p.deg,← p.slots]
  unfold Plan.degree Plan.slots
  have := p.plan.size
  omega


/-! ## Tree trace. First allocate the boundary cycle, then expand each
occurrence in its actual traversal orientation. Only the last edge of
the cycle is charged one unit of excess slack. -/

def chain (useRoots : Bool) : ℕ → Graph
  | 0 => ⟨1,[]⟩
  | j+1 => (chain useRoots j).grow (j+1) (useRoots && decide (j%2=0))

theorem chain_spec (a : Bool) (j : ℕ) :
    let G := chain a j
    Good 0 G ∧ G.n = j+1 ∧ G.s = j ∧ G.Q = (if a then (j+1)/2 else 0) ∧
    ∀ e ∈ G.edges, e.y = e.x+1 ∧ (e.take = true → e.y%2 = 0) := by
  induction j with
  | zero =>
    exact ⟨empty_good.fresh,rfl,rfl,by cases a <;> rfl,by simp [chain]⟩
  | succ j ih =>
    obtain ⟨hg,hn,hs,hq,hchain⟩ := ih
    dsimp only [chain]
    refine ⟨hg.grow hn.ge ?_,by rw [grow_n,hn],by rw [grow_s,hs],?_,?_⟩
    · intro h
      have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      refine ⟨by omega, ?_⟩
      intro e he' ht
      obtain ⟨hxy,hy⟩ := hchain e he'
      have hbound := (hg.bound e he').2
      have := hy ht
      simp [Edge.ends]
      omega
    · rw [grow_Q,hq]
      cases a <;> by_cases he : j%2=0 <;> simp [he] <;> omega
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · simp [hn]
        omega
      · exact hchain e he

def cycle (k : ℕ) : Graph :=
  let G := chain (decide (2 ≤ k)) (2*k-1)
  ⟨G.n,⟨G.n,1,false⟩ :: G.edges⟩

theorem cycle_spec {k : ℕ} (hk : 0 < k) :
    Good 1 (cycle k) ∧ (cycle k).n = 2*k ∧ (cycle k).s = 2*k ∧
    (cycle k).Q = if 2 ≤ k then k else 0 := by
  let G := chain (decide (2 ≤ k)) (2*k-1)
  obtain ⟨hg,hn,hs,hq,hpath⟩ := chain_spec (decide (2 ≤ k)) (2*k-1)
  change Good 0 G at hg
  change G.n = _ at hn
  change G.s = _ at hs
  change G.Q = _ at hq
  have hn' : G.n = 2*k := by omega
  have hs' : (cycle k).s = G.s+1 := rfl
  have hq' : (cycle k).Q = G.Q := rfl
  refine ⟨?_,hn',by omega,?_⟩
  · constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · change G.n ≤ G.n ∧ 1 ≤ G.n
        omega
      · exact hg.bound e he
    · intro e he hb
      rcases List.mem_cons.mp he with rfl|he
      · contradiction
      · exact hg.pos e he hb
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hg.compat⟩
      intro e he
      refine ⟨?_,fun hb => by contradiction⟩
      intro h eq
      have het : e.take = true := h.resolve_left (by simp)
      have h₁ : G.n ∈ e.ends := eq ▸ (by simp [Edge.ends] :
        G.n ∈ Edge.ends ⟨G.n,1,false⟩)
      have h₂ : 1 ∈ e.ends := eq ▸ (by simp [Edge.ends] :
        1 ∈ Edge.ends ⟨G.n,1,false⟩)
      have hxy := (hpath e he).1
      simp [Edge.ends] at h₁ h₂
      have hqpos : 0 < G.Q := by
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he,het⟩)
      by_cases hm : 2 ≤ k
      · omega
      · simp [hm] at hq
        omega
    · intro L
      have hb : (G.pairs L).card ≤ ((cycle k).pairs L).card := by
        apply card_le_card
        intro t ht
        obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        exact mem_image.mpr ⟨e,List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp he)),rfl⟩
      have := hg.budget L
      change (G.labels L).card + (G.s+1) ≤ _ + G.n + 1 + 1
      omega
  · rw [hq',hq]
    simp
    split <;> omega

def decorate (t : Tree) (k : ℕ) (G : Graph) : ℕ → Graph
  | 0 => G
  | i+1 => (t.compile (decide (i%2=0))).plan.run (i+1)
      (if i+1 = 2*k then 1 else i+2) (decorate t k G i)

theorem decorate_spec (t : Tree) {k i : ℕ} {G : Graph} (hg : Good 1 G)
    (hn : 2*k ≤ G.n) (hi : i ≤ 2*k) :
    let F := decorate t k G i
    Good 1 F ∧ G.n ≤ F.n ∧ F.n+i = G.n+i*t.counts.v ∧
    F.s+i = G.s+i*t.counts.d ∧ 4*G.Q+i*t.counts.H ≤ 4*F.Q := by
  induction i with
  | zero => simpa [decorate]
  | succ i ih =>
    obtain ⟨hg',hle,hn',hs',hq'⟩ := ih (by omega)
    let p := t.compile (decide (i%2=0))
    have hy : (if i+1 = 2*k then 1 else i+2) ≤ (decorate t k G i).n := by
      split <;> omega
    obtain ⟨h',h₁,h₂,h₃,_⟩ := p.plan.ok (x := i+1) hg' (by omega) hy
    have hd : p.plan.extra+1 = t.counts.d := p.deg
    have hv : p.plan.inside+1 = t.counts.v := p.slots
    have hH := p.high_eq
    unfold p at h₁ h₂ h₃ hd hv hH
    dsimp only [decorate]
    simp only [Nat.succ_mul i]
    refine ⟨h',?_,?_,?_,?_⟩ <;> omega

def treeTrace (t : Tree) (k : ℕ) : Graph := decorate t k (cycle k) (2*k)

theorem treeTrace_spec (t : Tree) {k : ℕ} (hk : 0 < k) :
    let G := treeTrace t k
    Good 1 G ∧ G.n = 2*k*t.counts.v ∧ G.s = 2*k*t.counts.d ∧
    G.n ≤ 2*G.s ∧
    2*k*t.counts.H + 4*(if 2 ≤ k then k else 0) ≤ 4*G.Q := by
  obtain ⟨hg,hn,hs,hq⟩ := cycle_spec hk
  obtain ⟨hf,_,hn',hs',hq'⟩ := decorate_spec t hg hn.ge le_rfl
  have hh := Nat.mul_le_mul_left (2*k) t.size
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2*k) 2] at hh
  dsimp only [treeTrace]
  refine ⟨hf,?_,?_,?_,?_⟩ <;> omega


/-! ## Frame traces

Read both copies outwards from the midpoint. The left (adjoint)
copy has both its order and orientation reversed by this traversal.
The terminal W-slots join consecutive open ends without any further
identifications. The optional diagonal mask is an edge to symbol 0.
-/

def forest : List Tree → Arm
  | [] => .nil
  | t::ts => .child (t.compile false).plan (forest ts)

theorem forest_counts (ts : List Tree) :
    (forest ts).masks = (ts.map fun t => t.counts.d).sum ∧
    (forest ts).symbols = (ts.map fun t => t.counts.v).sum ∧
    (forest ts).H = (ts.map fun t => t.counts.H).sum ∧
    (forest ts).links = 0 ∧ (forest ts).arity = ts.length := by
  induction ts with
  | nil => simp [forest,Arm.nil]
  | cons t ts ih =>
    obtain ⟨hd,hv,hh,hl,hq⟩ := ih
    simp [forest,Arm.child,Compiled.deg,Compiled.slots,Compiled.high_eq,hd,hv,hh,hl,hq]

inductive Center where
  | pin | plain | mark
deriving DecidableEq, Repr

def Center.start : Center → Graph → Graph
  | .pin,G => G
  | .plain,G => G.fresh
  | .mark,G => G.grow 0 false

def Center.vertex : Center → Graph → ℕ
  | .pin,_ => 0
  | _,G => G.n+1

theorem Center.start_spec (a : Center) {G : Graph} (h : Good 0 G) :
    let G' := a.start G
    Good 0 G' ∧ a.vertex G ≤ G'.n ∧ G'.n + (if a = pin then 1 else 0) = G.n+1 ∧
    G'.s = G.s + (if a = mark then 1 else 0) ∧ G'.Q = G.Q := by
  cases a with
  | pin => exact ⟨h,Nat.zero_le _,rfl,rfl,rfl⟩
  | plain => exact ⟨h.fresh,le_rfl,rfl,rfl,rfl⟩
  | mark => exact ⟨h.grow (Nat.zero_le _) (by simp),le_rfl,rfl,rfl,by simp [start]⟩

def oneFrame (f : Arm) (a : Center) (G : Graph) : Graph :=
  f.run (a.vertex G) false (f.run (a.vertex G) false (a.start G))

theorem oneFrame_spec (f : Arm) (a : Center) {G : Graph} (h : Good 0 G) :
    let F := oneFrame f a G
    Good 0 F ∧ F.n + (if a = .pin then 1 else 0) = G.n+2*f.symbols+1 ∧
    F.s = G.s+2*f.masks+(if a = .mark then 1 else 0) ∧
    4*G.Q+2*f.H ≤ 4*F.Q := by
  obtain ⟨hg,hx,hn,hs,hq⟩ := a.start_spec h
  obtain ⟨h₁,n₁,s₁,q₁,_⟩ := f.ok (b := false) hg hx (by simp)
  obtain ⟨h₂,n₂,s₂,q₂,_⟩ := f.ok (x := a.vertex G) (b := false) h₁ (by omega) (by simp)
  dsimp only [oneFrame]
  exact ⟨h₂,by omega,by omega,by omega⟩

def frameTrace (ts : List Tree) : List Center → Graph
  | [] => ⟨0,[]⟩
  | a::tail => oneFrame (forest ts) a (frameTrace ts tail)

theorem frameTrace_spec (ts : List Tree) (cs : List Center) :
    let G := frameTrace ts cs
    let f := forest ts
    let k := cs.length
    Good 0 G ∧ G.n+cs.count .pin = 2*k*f.symbols+k ∧
    G.s = 2*k*f.masks + cs.count .mark ∧
    2*k*f.H ≤ 4*G.Q := by
  induction cs with
  | nil => simpa [frameTrace,s,Q] using empty_good
  | cons a tail ih =>
    obtain ⟨h,hn,hs,hq⟩ := ih
    obtain ⟨h',hn',hs',hq'⟩ := oneFrame_spec (forest ts) a h
    dsimp only [frameTrace]
    rw [List.length_cons,Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    refine ⟨h',?_,?_,?_⟩
    · cases a <;> simp at hn' ⊢ <;> omega
    · cases a <;> simp at hs' ⊢ <;> omega
    · omega

theorem frameTrace_size (ts : List Tree) (ht : ts ≠ []) (cs : List Center) :
    (frameTrace ts cs).n ≤ 2*(frameTrace ts cs).s := by
  obtain ⟨_,hn,hs,_⟩ := frameTrace_spec ts cs
  obtain ⟨_,_,_,hl,hq⟩ := forest_counts ts
  have hlen := List.length_pos_of_ne_nil ht
  have hsize := (forest ts).size
  have hj : 2*(forest ts).symbols + 1 ≤ 2*(2*(forest ts).masks) := by omega
  have hmul := Nat.mul_le_mul_left cs.length hj
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm cs.length 2,
    Nat.mul_left_comm cs.length 2, Nat.mul_left_comm cs.length 2] at hmul
  rw [Nat.mul_assoc] at hn hs
  omega


/-! ## Matching as a finite set of occurrences -/
namespace Graph
def edge (G : Graph) (i : Fin G.s) : Edge := G.edges.get i

def chosen (G : Graph) : Finset (Fin G.s) := univ.filter fun i => (G.edge i).take = true

@[simp] theorem mem_chosen {G : Graph} {i : Fin G.s} :
    i ∈ G.chosen ↔ (G.edge i).take = true := by simp [chosen]

theorem chosen_card (G : Graph) : G.chosen.card = G.Q := by
  have h (es : List Edge) :
      (univ.filter fun i : Fin es.length => (es.get i).take = true).card =
        (es.filter Edge.take).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      refine (Fin.card_filter_univ_succ (n := es.length) (fun i => ((e::es).get i).take = true)).trans ?_
      change (if e.take = true then
          (univ.filter fun i : Fin es.length => (es.get i).take = true).card + 1 else
          (univ.filter fun i : Fin es.length => (es.get i).take = true).card) = _
      rw [ih]
      by_cases he : e.take = true <;> simp [he]
  exact h G.edges

variable {G : Graph} {c : ℕ} {i j : Fin G.s}

theorem Good.edge_bound (h : Good c G) (i : Fin G.s) :
    (G.edge i).x ≤ G.n ∧ (G.edge i).y ≤ G.n := h.bound _ (List.get_mem _ _)

theorem Good.unpinned (h : Good c G) (hi : i ∈ G.chosen) :
    0 < (G.edge i).x ∧ 0 < (G.edge i).y ∧ (G.edge i).x ≠ (G.edge i).y :=
  h.pos _ (List.get_mem _ _) (mem_chosen.mp hi)

theorem Good.no_parallel (h : Good c G) (hi : i ∈ G.chosen) (hne : i ≠ j) :
    (G.edge i).ends ≠ (G.edge j).ends := by
  have hc := List.pairwise_iff_get.mp h.compat
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (hc i j hlt).1 (.inl (mem_chosen.mp hi))
  · exact Ne.symm ((hc j i hgt).1 (.inr (mem_chosen.mp hi)))

theorem Good.disjoint (h : Good c G) (hi : i ∈ G.chosen) (hj : j ∈ G.chosen)
    (hne : i ≠ j) : Disjoint (G.edge i).ends (G.edge j).ends := by
  have hc := List.pairwise_iff_get.mp h.compat
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (hc i j hlt).2 (mem_chosen.mp hi) (mem_chosen.mp hj)
  · exact ((hc j i hgt).2 (mem_chosen.mp hj) (mem_chosen.mp hi)).symm

theorem Good.matching (h : Good c G) :
    Fast.Matching.IsMatching G.chosen (fun z i => z ∈ (G.edge i).ends) := by
  intro z i hi j hj hzi hzj
  exact Classical.byContradiction fun hne =>
    disjoint_left.mp (h.disjoint hi hj hne) hzi hzj

theorem pairs_eq (G : Graph) (L : ℕ → ℕ) :
    G.pairs L = univ.image (fun i : Fin G.s => Edge.code L (G.edge i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp he)
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨G.edge i,List.mem_toFinset.mpr (List.get_mem _ _),rfl⟩

end Graph
end Fast.TraceGraph

