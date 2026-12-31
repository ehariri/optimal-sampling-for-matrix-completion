import Fast.ExpansionPath
/-!
# Nested entrywise masks and matrix products

The entry expansion is stated against every test function of the old
symbols. This is what permits recursive use with one and the same mask.
The path itself is chosen before the multiplier, and before any labels.
-/
noncomputable section
namespace Fast.Expansion
open TraceGraph TraceGraph.Graph Finset
open scoped Classical Matrix
variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype X]

abbrev Kernel (X 𝕜 : Type) := Mask X → Matrix X X 𝕜

def masked (A : Kernel X 𝕜) : Kernel X 𝕜 :=
  fun ξ => Matrix.of fun i j => scale ξ i j * A ξ i j

/-- The outer mask of the node is already attached to the graph.
A is the matrix *inside* that mask. -/
def Inside (u : X → E) (t : Plan) (A : Kernel X 𝕜) :=
  ∀ {c G x y}, Good c G → x ≤ G.n → y ≤ G.n →
    let F := t.run x y G
    ∃ p : Path 𝕜 E x y, p.bounded F.n ∧ p.cover G.n F.n ∧
      p.len = t.slots ∧ ∀ ξ : Mask X, ∀ o : X, ∀ f : Lab X → 𝕜, Dep G.n f →
      total ξ o F (fun a => p.wt u a * f a) =
      total ξ o G (fun a => A ξ (a x) (a y) * f a)

/-- The arm acts on a test vector indexed by its final symbol. -/
def Open (u : X → E) (r : Arm) (A : Kernel X 𝕜) :=
  ∀ {c G x} {b : Bool}, Good c G → x ≤ G.n → (b = true → G.free x) →
    let F := r.run x b G
    ∃ y, ∃ p : Path 𝕜 E x y, p.bounded F.n ∧ p.cover G.n F.n ∧
      p.len = r.symbols ∧ ∀ ξ : Mask X, ∀ o : X, ∀ f : Lab X → X → 𝕜, Dep G.n f →
      total ξ o F (fun a => p.wt u a * f a (a y)) =
      total ξ o G (fun a => ∑ j, A ξ (a x) j * f a j)

theorem open_nil (u : X → E) : Open (𝕜 := 𝕜) u Arm.nil (fun _ => 1) := by
  intro c G x b hg hx _
  refine ⟨x, .nil x, ?_, ?_, rfl, ?_⟩
  · intro j hj
    change j = x at hj
    exact hj ▸ hx
  · intro i hi hi'
    exact (not_lt_of_ge hi' hi).elim
  · intro ξ o f hf
    simp [Arm.nil, Path.wt, Matrix.one_apply]

variable {u : X → E} {r : Arm} {t : Plan} {A B : Kernel X 𝕜}

theorem open_connector (d : Slot 𝕜 E) (hr : Open u r B) :
    Open u r.connector (fun ξ => d.kernel u * B ξ) := by
  intro c G x b hg hx _
  obtain ⟨y,p,hp,hc,hl,he⟩ := hr (x := G.n+1) (b := b) hg.fresh le_rfl
    (fun _ => hg.free_fresh)
  let F := r.run (G.n+1) b G.fresh
  have hy : G.n+1 ≤ F.n := hp _ p.left
  refine ⟨y,(Path.one x (G.n+1) d).cat p,?_,?_,?_,?_⟩
  · exact Path.bounded.cat (fun j hj => by
      rcases hj with rfl|rfl
      · exact (hx.trans (Nat.le_succ _)).trans hy
      · exact hy) hp
  · intro i hi hi'
    by_cases hz : i = G.n+1
    · exact .inl (.inr hz)
    · exact .inr (hc i (show G.n+1 < i by omega) hi')
  · change 1 + p.len = r.symbols + 1
    omega
  · intro ξ o f hf
    let g := fun (a : Lab X) j => d.kernel u (a x) (a (G.n+1)) * f a j
    have hd : Dep G.fresh.n g := by
      intro a a' h
      unfold g
      rw [hf (h.mono (Nat.le_succ _)),h x (hx.trans (Nat.le_succ _)),h (G.n+1) le_rfl]
    refine (total_congr (g := fun a => p.wt u a * g a (a y)) ?_).trans
      ((he ξ o g hd).trans ?_)
    · intro a _
      dsimp [Path.wt,g]
      ac_rfl
    · rw [total_fresh ξ o hg]
      apply total_congr
      intro a _
      simp only [g, hf (same_put a G.n _), same_put a G.n _ _ hx,
        Function.update_self,Matrix.mul_apply,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl fun j _ => by ac_rfl

theorem open_child (ht : Inside u t A) (hr : Open u r B) :
    Open u (Arm.child t r) (fun ξ => masked A ξ * B ξ) := by
  intro c G x b hg hx hb
  let J := G.grow x b
  let F := t.run x (G.n+1) J
  have hj := hg.grow hx hb
  obtain ⟨p,hp,hc,hl,he⟩ := ht (x := x) (y := G.n+1) hj
    (hx.trans (Nat.le_succ _)) le_rfl
  obtain ⟨hF,hn,_,_,hfree⟩ := t.ok (x := x) (y := G.n+1) hj
    (hx.trans (Nat.le_succ _)) le_rfl
  have hy : G.n+1 ≤ F.n := hp _ p.right
  have hh : (!b) = true → F.free (G.n+1) := by
    intro h
    apply hfree _ le_rfl
    cases b
    · exact hg.free_grow_false _
    · contradiction
  obtain ⟨z,q,hq,hq',hl',he'⟩ := hr (b := !b) hF hy hh
  have hf : F.n ≤ (r.run (G.n+1) (!b) F).n :=
    ((r.ok hF hy hh).2.1).symm ▸ Nat.le_add_right F.n _
  refine ⟨z,p.cat q, (hp.mono hf).cat hq,?_,?_,?_⟩
  · refine Path.cover.cat ?_ hq'
    intro j hj' hj''
    by_cases hz : j = G.n+1
    · exact hz ▸ p.right
    · exact hc _ (show G.n+1 < j by omega) hj''
  · exact congrArg₂ (· + ·) hl hl'
  · intro ξ o f hd
    let g := fun (a : Lab X) j => p.wt u a * f a j
    have hgd : Dep F.n g := by
      intro a a' h
      unfold g
      rw [show p.wt u a = p.wt u a' from Path.wt_dep u hp h,hd (h.mono ((Nat.le_succ _).trans hy))]
    let v := fun (a : Lab X) => ∑ j, B ξ (a (G.n+1)) j * f a j
    have hv : Dep J.n v := by
      intro a a' h
      unfold v
      rw [h (G.n+1) le_rfl,hd (h.mono (Nat.le_succ _))]
    refine (total_congr (g := fun a => q.wt u a * g a (a z)) ?_).trans
      ((he' ξ o g hgd).trans ?_)
    · intro a _
      dsimp [Path.wt,g]
      ac_rfl
    refine (total_congr (g := fun a => p.wt u a * v a) ?_).trans
      ((he ξ o v hv).trans ?_)
    · intro a _
      simp only [g,v,mul_sum]
      exact sum_congr rfl fun j _ => by ac_rfl
    rw [total_grow ξ o hg hx]
    apply total_congr
    intro a _
    simp only [v,hd (same_put a G.n _),same_put a G.n _ _ hx,Function.update_self,
      Matrix.mul_apply,sum_mul,masked,Matrix.of_apply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ac_rfl


theorem inside_node [FiniteDimensional 𝕜 E] {l : Arm} (d : Slot 𝕜 E)
    (h : l.links + r.links ≤ l.arity + r.arity)
    (hl : Open u l A) (hr : Open u r B) :
    Inside u (Plan.node l r h) (fun ξ => A ξ * d.kernel u * (B ξ)ᴴ) := by
  intro c G x y hg hx hy
  obtain ⟨i,p,hp,hpc,hpl,he⟩ := hl (b := false) hg hx (by simp)
  obtain ⟨hL,hs,_⟩ := l.ok (b := false) hg hx (by simp)
  let L := l.run x false G
  have hle : G.n ≤ L.n := hs.ge.trans' (Nat.le_add_right _ _)
  obtain ⟨j,q,hq,hqc,hql,he'⟩ := hr (b := false) hL (hy.trans hle) (by simp)
  let R := r.run y false L
  have hle' : L.n ≤ R.n := le_trans (Nat.le_add_right _ _)
    (r.ok (b := false) hL (hy.trans hle) (by simp)).2.1.ge
  refine ⟨(p.cat (.one i j d)).cat q.rev, ?_, ?_, ?_, ?_⟩
  · refine ((hp.mono hle').cat ?_).cat hq.rev
    intro z hz
    rcases hz with rfl|rfl
    · exact (hp _ p.right).trans hle'
    · exact hq _ q.right
  · exact Path.cover.cat (fun z hz hz' => .inl (hpc z hz hz')) hqc.rev
  · simp only [Path.len,Path.len_rev,hpl,hql,Plan.node,Plan.slots]
    omega
  · intro ξ o f hf
    let a := fun (s : Lab X) j => star (p.wt u s * d.kernel u (s i) j * f s)
    have ha : Dep L.n a := by
      intro s t ht
      unfold a
      rw [show p.wt u s = p.wt u t from Path.wt_dep u hp ht,
        ht i (hp _ p.right), hf (ht.mono hle)]
    let b := fun (s : Lab X) i =>
      ∑ j, d.kernel u i j * star (B ξ (s y) j) * f s
    have hb : Dep G.n b := by
      intro s t ht
      unfold b
      rw [ht y hy,hf ht]
    have eq := congrArg star (he' ξ o a ha)
    rw [total_star,total_star] at eq
    refine (total_congr ?_).trans (eq.trans ((total_congr ?_).trans ((he ξ o b hb).trans ?_)))
    · intro s _
      simp only [Path.wt,Path.wt_rev,a,star_mul,star_star]
      ac_rfl
    · intro s _
      simp only [a,b,← starRingEnd_apply,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
      exact sum_congr rfl fun j _ => by ac_rfl
    · apply total_congr
      intro s _
      simp only [b,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ac_rfl

/-! Decorated versions of the recursive syntax. The second arm is
stored in outward order, so its matrix is adjointed in the product.
This allows arbitrary contraction slots in the forward orientation. -/

mutual
  inductive Node (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    | node (l : Branch 𝕜 E) (slot : Slot 𝕜 E) (r : Branch 𝕜 E)
  inductive Branch (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    | nil
    | cons (slot : Option (Slot 𝕜 E)) (child : Node 𝕜 E) (tail : Branch 𝕜 E)
end

mutual
  def Node.shape : Node 𝕜 E → Tree
    | .node l _ r => .node l.shape r.shape
  def Branch.shape : Branch 𝕜 E → Side
    | .nil => .nil
    | .cons d t r => .cons d.isSome t.shape r.shape
end

mutual
  def Node.inner (u : X → E) : Node 𝕜 E → Kernel X 𝕜
    | .node l d r => fun ξ => l.mat u ξ * d.kernel u * (r.mat u ξ)ᴴ
  def Branch.mat (u : X → E) : Branch 𝕜 E → Kernel X 𝕜
    | .nil => fun _ => 1
    | .cons none t r => fun ξ => masked (t.inner u) ξ * r.mat u ξ
    | .cons (some d) t r => fun ξ => d.kernel u * (masked (t.inner u) ξ * r.mat u ξ)
end

def Node.mat (u : X → E) (t : Node 𝕜 E) := masked (t.inner u)

variable [FiniteDimensional 𝕜 E]
set_option linter.unusedSectionVars false in
mutual
  theorem Node.inside (u : X → E) (t : Node 𝕜 E) :
      Inside u (t.shape.compile false).plan (t.inner u) := by
    cases t with
    | node l d r =>
      exact inside_node d (Nat.add_le_add (l.shape.compile false).count
        (r.shape.compile false).count) (l.expand u) (r.expand u)
  theorem Branch.expand (u : X → E) (a : Branch 𝕜 E) :
      Open u (a.shape.compile false).a (a.mat u) := by
    cases a with
    | nil => exact open_nil u
    | cons slot t r =>
      cases slot with
      | none => exact open_child (t.inside u) (r.expand u)
      | some d => exact open_connector d (open_child (t.inside u) (r.expand u))
end

def rowMatrix (u : X → E) (ts : List (Node 𝕜 E)) : Kernel X 𝕜 :=
  fun ξ => (ts.map (fun t => t.mat u ξ)).prod

theorem row_open (u : X → E) (ts : List (Node 𝕜 E)) :
    Open u (forest (ts.map Node.shape)) (rowMatrix u ts) := by
  induction ts with
  | nil => exact open_nil u
  | cons t ts ih => exact open_child (t.inside u) ih

end Fast.Expansion

