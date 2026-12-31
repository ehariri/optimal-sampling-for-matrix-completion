import Fast.ExpansionRoots
import Fast.ExpansionWord
/-!
# The actual trace of a nested masked matrix

For the adjoint root the graph builder calls the ordinary plan with swapped
endpoints. This convention preserves the whole interior of a subtree when
taking its adjoint. As in the purely combinatorial construction, expansion
starts at the boundary cycle, and new symbols are numbered consecutively.
-/
noncomputable section
namespace Fast.Expansion
open TraceGraph TraceGraph.Graph Finset
open scoped Classical Matrix
variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def turn (p : Plan) : Plan where
  run x y G := p.run y x G
  extra := p.extra
  inside := p.inside
  H := p.H
  size := p.size
  ok := fun h hx hy => p.ok h hy hx

def direction (p : Plan) (i : ℕ) := if i%2 = 0 then turn p else p

theorem dir_stat (p : Plan) (i : ℕ) :
    (direction p i).extra = p.extra ∧ (direction p i).inside = p.inside ∧
    (direction p i).H = p.H := by unfold direction; split <;> exact ⟨rfl,rfl,rfl⟩

def expandCycle (p : Plan) (k : ℕ) : ℕ → Graph
  | 0 => cycle k
  | i+1 => (direction p i).run (addr k i) (addr k (i+1)) (expandCycle p k i)

theorem addr_bound {i k : ℕ} (h : i ≤ 2*k) (hk : 0 < k) : addr k i ≤ 2*k := by
  unfold addr
  split <;> omega

theorem expandCycle_spec (p : Plan) {k i : ℕ} (hk : 0 < k) (hi : i ≤ 2*k) :
    let F := expandCycle p k i
    Good 1 F ∧ 2*k ≤ F.n ∧ F.n = 2*k+i*p.inside ∧ F.s = 2*k+i*p.extra ∧
    4*(if 2 ≤ k then k else 0) + i*p.H ≤ 4*F.Q := by
  induction i with
  | zero =>
    obtain ⟨h,hn,hs,hq⟩ := cycle_spec hk
    simp only [expandCycle,zero_mul,add_zero]
    exact ⟨h,hn.ge,hn,hs,by rw [hq]⟩
  | succ i ih =>
    have hi' : i ≤ 2*k := by omega
    obtain ⟨g,l,n,s,q⟩ := ih hi'
    obtain ⟨g',n',s',q',_⟩ := (direction p i).ok g
      ((addr_bound hi' hk).trans l) ((addr_bound hi hk).trans l)
    obtain ⟨a,b,c⟩ := dir_stat p i
    dsimp only [expandCycle]
    rw [Nat.succ_mul i,Nat.succ_mul i,Nat.succ_mul i]
    exact ⟨g',by omega,by omega,by omega,by omega⟩

def traceSkeleton (t : Tree) (k : ℕ) := expandCycle (t.compile false).plan k (2*k)

theorem traceSkeleton_spec (t : Tree) {k : ℕ} (hk : 0 < k) :
    let G := traceSkeleton t k
    Good 1 G ∧ G.n = 2*k*t.counts.v ∧ G.s = 2*k*t.counts.d ∧
    G.n ≤ 2*G.s ∧
    2*k*t.counts.H + 4*(if 2 ≤ k then k else 0) ≤ 4*G.Q := by
  obtain ⟨h,_,hn,hs,hq⟩ := expandCycle_spec (t.compile false).plan hk le_rfl
  have hh := Nat.mul_le_mul_left (2*k) t.size
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2*k) 2] at hh
  have nv : (traceSkeleton t k).n = 2*k*t.counts.v := by
    rw [← (t.compile false).slots,Plan.slots,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact hn
  have sd : (traceSkeleton t k).s = 2*k*t.counts.d := by
    rw [← (t.compile false).deg,Plan.degree,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact hs
  refine ⟨h,nv,sd,by omega,?_⟩
  rw [← (t.compile false).high_eq,Nat.add_comm]
  exact hq

variable [FiniteDimensional 𝕜 E] [Fintype X] {u : X → E} {p : Plan} {A : Kernel X 𝕜}

theorem direction_inside (h : Inside u p A) (i : ℕ) :
    Inside u (direction p i) (fun ξ => orient (A ξ) i) := by
  unfold direction orient
  split
  · intro c G x y hg hx hy
    obtain ⟨r,hr,hc,hl,he⟩ := h hg hy hx
    refine ⟨r.rev, hr.rev,hc.rev,(Path.len_rev _).trans hl,?_⟩
    intro ξ o f hf
    have hd : Dep G.n (fun a => star (f a)) := fun _ _ h' => congrArg star (hf h')
    have eq := congrArg star (he ξ o _ hd)
    rw [total_star,total_star] at eq
    simpa only [Path.wt_rev,Matrix.conjTranspose_apply,star_mul,star_star,mul_comm] using eq
  · exact h

set_option maxHeartbeats 800000 in
theorem expandCycle_path (h : Inside u p A) {k i : ℕ} (hk : 0 < k) (hi : i ≤ 2*k) :
    let F := expandCycle p k i
    ∃ r : Path 𝕜 E 1 (addr k i), r.bounded F.n ∧ r.cover (2*k) F.n ∧
      (∀ j ≤ i, r.hit (addr k j)) ∧ r.len = i*p.slots ∧
      ∀ ξ : Mask X, ∀ o : X, ∀ f : Lab X → 𝕜, Dep (2*k) f →
      total ξ o F (fun a => r.wt u a * f a) =
      total ξ o (cycle k) (fun a => rootWeight k (A ξ) a i * f a) := by
  induction i with
  | zero =>
    have hz : addr k 0 = 1 := by simp [addr]
    obtain ⟨_,hn,_⟩ := cycle_spec hk
    dsimp only [expandCycle]
    rw [hz]
    refine ⟨.nil 1,?_,?_,?_,by simp [Path.len],fun _ _ _ _ => rfl⟩
    · intro j hj
      change j = 1 at hj
      omega
    · intro j hj hj'
      omega
    · intro j hj
      have : j = 0 := by omega
      rw [this,hz]
      rfl
  | succ i ih =>
    have hi' : i ≤ 2*k := by omega
    obtain ⟨r,hr,hc,hh,hl,he⟩ := ih hi'
    obtain ⟨hg,hg',_⟩ := expandCycle_spec p hk hi'
    have hx := addr_bound hi' hk
    have hy := addr_bound hi hk
    obtain ⟨q,hq,hqc,hql,hqe⟩ := direction_inside h i hg (hx.trans hg') (hy.trans hg')
    have hm := ((direction p i).ok hg (hx.trans hg') (hy.trans hg')).2.1
    dsimp only [expandCycle]
    refine ⟨r.cat q,(hr.mono ((Nat.le_add_right _ _).trans hm.ge)).cat hq,
      hc.cat hqc,?_,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with h'|h'
      · rw [h']; exact .inr q.right
      · exact .inl (hh j (Nat.le_of_lt_succ h'))
    · simp only [Path.len,hl,hql,Plan.slots,(dir_stat p i).2.1,Nat.succ_mul i]
    · intro ξ o f hf
      let B := orient (A ξ) i
      let g := fun (a : Lab X) => B (a (addr k i)) (a (addr k (i+1))) * f a
      have hd : Dep (2*k) g := by
        intro a b h'
        unfold g
        rw [h' _ hx,h' _ hy,hf h']
      have hd' : Dep (expandCycle p k i).n (fun a => r.wt u a * f a) := by
        intro a b h'
        exact congrArg₂ (· * ·) (Path.wt_dep u hr h') (hf (h'.mono hg'))
      refine (total_congr ?_).trans ((hqe ξ o _ hd').trans
        ((total_congr ?_).trans ((he ξ o g hd).trans ?_)))
      · intro a _
        dsimp only [Path.wt]
        ac_rfl
      · intro a _
        dsimp only [g,B]
        ac_rfl
      · apply total_congr
        intro a _
        dsimp only [rootWeight,g,B]
        ac_rfl

/-- One cyclic word works simultaneously for all symmetric masks and
all anchor choices. The root values can be arbitrarily dependent. -/
theorem tree_expansion (u : X → E) (t : Node 𝕜 E) {k : ℕ} (hk : 0 < k) :
    let G := traceSkeleton t.shape k
    ∃ w : Word 𝕜 E X G, w.length = G.n ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      Matrix.trace (((t.mat u ξ)ᴴ * t.mat u ξ)^k) =
        WordSum (traceSkeleton_spec t.shape hk).1 u w ξ o := by
  obtain ⟨hg,hn,_⟩ := traceSkeleton_spec t.shape hk
  have base := expandCycle_path (t.inside u) hk le_rfl
  have hz : addr k (2*k) = 1 := by simp [addr]
  rw [hz] at base
  obtain ⟨p,hp,hc,hh,hl,he⟩ := base
  have cover : p.cover 0 (traceSkeleton t.shape k).n := by
    intro i hi hi'
    by_cases hb : 2*k < i
    · exact hc i hb hi'
    · have haddr : addr k (i-1) = i := by unfold addr; split <;> omega
      exact haddr ▸ hh (i-1) (by omega)
  have hv : p.len = (traceSkeleton t.shape k).n :=
    hl.trans ((congrArg (2*k*·) (t.shape.compile false).slots).trans hn.symm)
  have hs : 0 < p.len := by
    rw [hl,Plan.slots]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨w,hw,hcov,hres⟩ := closed_sum hg u p hp cover hs
  refine ⟨w,hw.trans hv,hcov,?_⟩
  intro ξ o
  have h := he ξ o (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h
  exact (cycle_eval ξ o (t.inner u) hk).symm.trans (h.symm.trans (hres ξ o))

end Fast.Expansion

