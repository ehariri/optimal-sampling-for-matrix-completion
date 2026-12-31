import Fast.ExpansionFrame

/-!
# Counting visits to the prescribed label

We refine the path construction in Fast.ExpansionFrame by tracking the
number of visits to symbol zero. A path counts each edge at its source.
Before the final bridge closes a path, its last endpoint must therefore
be counted separately. Every pinned center contributes at least once
even if the intervening arm is empty.
-/
noncomputable section
namespace Fast.Sharp
open TraceGraph TraceGraph.Graph Finset Expansion
open scoped Classical Matrix

variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {I : Type} [DecidableEq I] [Zero I]

def hits : List (Cycle.Visit 𝕜 E I X) → ℕ
  | [] => 0
  | .free i _ _ :: w => (if i = 0 then 1 else 0) + hits w
  | .pin _ _ _ :: w => hits w

theorem hits_append (u v : List (Cycle.Visit 𝕜 E I X)) : hits (u ++ v) = hits u + hits v := by
  induction u with
  | nil => simp [hits]
  | cons t u ih => cases t <;> simp [hits,ih,add_assoc]

def count : {x y : ℕ} → Path 𝕜 E x y → ℕ
  | _,_,.nil _ => 0
  | _,_,.one x _ _ => if x = 0 then 1 else 0
  | _,_,.cat p q => count p + count q

theorem count_left {x y : ℕ} (p : Path 𝕜 E x y) :
    (if x = 0 then 1 else 0) ≤ count p + (if y = 0 then 1 else 0) := by
  induction p with
  | nil => simp [count]
  | one => exact Nat.le_add_right _ _
  | cat p q hp hq => rw [count];omega

theorem hits_visits {x y : ℕ} (p : Path 𝕜 E x y) (m : ℕ) :
    hits (p.visits (clamp m) (X := X)) ≥ count p := by
  induction p with
  | nil => exact le_rfl
  | one x y d =>
    by_cases hx : x = 0
    · have he : clamp m 0 = 0 := by rw [clamp_eq (Nat.zero_le _)];rfl
      simp [Path.visits,hits,hx,he,count]
    · simp [count,hx]
  | cat p q hp hq => rw [Path.visits,hits_append,count];omega

variable [Fintype X] [FiniteDimensional 𝕜 E] {u : X → E} {A : Kernel X 𝕜} {f : Arm}

theorem anchored_closed_sum {G : Graph} {c : ℕ} {x : ℕ} (hg : G.Good c) (u : X → E)
    (p : Path 𝕜 E x x) (hp : p.bounded G.n) (hc : p.cover 0 G.n)
    (hl : 0 < p.len) :
    ∃ w : Word 𝕜 E X G, w.length = p.len ∧ count p ≤ hits w ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      total ξ o G (fun a => p.wt u a) = WordSum hg u w ξ o := by
  let r := clamp G.n
  refine ⟨p.visits r, Path.visits_length r p, hits_visits _ _, ?_,?_⟩
  · intro z hz
    have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz (Fin.ext h)
    have he : r z.val = z := clamp_eq (Nat.le_of_lt_succ z.isLt)
    rw [← he]
    rcases p.hit_support (X := X) r z.val (hc _ hpos (Nat.le_of_lt_succ z.isLt)) with h|h
    · exact h
    · rcases p.first_or_empty (X := X) r with ⟨h0,_⟩|⟨d,w,hw⟩
      · omega
      · rw [h,hw]
        simp [Cycle.support]
  · intro ξ o
    let f : (Fin (G.n+1) → X) → 𝕜 := fun a =>
      factors hg ξ a • Cycle.coefficient (fun j => Cycle.gram 𝕜 (u j)) (p.visits r) a
    refine Eq.trans ?_ (draw_eq o G.n f)
    unfold total
    congr 1
    funext a
    have eq : Same G.n (initial G.n a ∘ r) a := by
      intro i hi
      exact congrArg a (min_eq_left hi)
    dsimp only [f]
    rw [factors_initial,Path.closed u r _ p hl,
      show p.wt u (initial G.n a ∘ r) = p.wt u a from Path.wt_dep u hp eq]
    exact (RCLike.real_smul_eq_coe_mul _ _).symm


set_option maxHeartbeats 800000 in
theorem anchored_path (h : Open u f A) (a : Center) {G : Graph} (hg : Good 0 G) :
    let F := oneFrame f a G
    ∃ x y, ∃ r : Path 𝕜 E x y, r.bounded F.n ∧ r.cover G.n F.n ∧ r.len = 2*f.symbols ∧
      (if a = .pin then 1 else 0) ≤ count r + (if y = 0 then 1 else 0) ∧
      ∀ ξ : Mask X, ∀ o : X, ∀ b : Lab X → X → X → 𝕜, Dep G.n b →
      total ξ o F (fun l => r.wt u l * b l (l x) (l y)) =
      total ξ o G (fun l => ∑ i, ∑ j, middle (A ξ) ξ o a i j * b l i j) := by
  let J := a.start G
  let z := a.vertex G
  obtain ⟨hj,hz,hjn,_⟩ := a.start_spec hg
  have hle : G.n ≤ J.n := by
    unfold J
    split at hjn <;> omega
  obtain ⟨x,p,hp,hpc,hpl,he⟩ := h (b := false) hj hz (by simp)
  obtain ⟨hL,hs,_⟩ := f.ok (b := false) hj hz (by simp)
  let L := f.run z false J
  have hle' : J.n ≤ L.n := (Nat.le_add_right _ _).trans hs.ge
  obtain ⟨y,q,hq,hqc,hql,he'⟩ := h (b := false) hL (hz.trans hle') (by simp)
  have hle'' : L.n ≤ (oneFrame f a G).n := (Nat.le_add_right _ _).trans
    (f.ok (b := false) hL (hz.trans hle') (by simp)).2.1.ge
  refine ⟨x,y,p.rev.cat q,(hp.rev.mono hle'').cat hq,?_,?_,?_,?_⟩
  · refine Path.cover.cat ?_ hqc
    intro j hj' htop
    by_cases hj0 : J.n < j
    · exact hpc.rev j hj0 htop
    · have eq : j = a.vertex G := by
        cases a <;> simp [J,Center.start,Center.vertex] at hj0 ⊢ <;> omega
      rw [eq]
      exact p.rev.right
  · rw [Path.len,Path.len_rev,hpl,hql,two_mul]
  · rw [count]
    have hcount := count_left q
    have heq : (if a = .pin then 1 else 0) ≤ (if a.vertex G = 0 then 1 else 0) := by
      cases a <;> simp [Center.vertex]
    omega
  · intro ξ o b hb
    let g := fun (l : Lab X) j => p.rev.wt u l * b l (l x) j
    have hgd : Dep L.n g := by
      intro l m h'
      unfold g
      rw [show p.rev.wt u l = p.rev.wt u m from Path.wt_dep u hp.rev h',
        h' _ (hp _ p.right),hb (h'.mono (hle.trans hle'))]
    let v := fun (l : Lab X) i => star (∑ j, A ξ (l z) j * b l i j)
    have hv : Dep J.n v := by
      intro l m h'
      unfold v
      rw [h' z hz,hb (h'.mono hle)]
    let w := fun (l : Lab X) (u₀ : X) =>
      ∑ i, star (A ξ u₀ i) * ∑ j, A ξ u₀ j * b l i j
    have hw : Dep G.n w := by
      intro l m h'
      unfold w
      rw [hb h']
    have eq := congrArg star (he ξ o v hv)
    rw [total_star,total_star] at eq
    refine (total_congr (g := fun l => q.wt u l * g l (l y)) ?_).trans
      ((he' ξ o g hgd).trans ?_)
    · intro l _
      dsimp only [Path.wt,g]
      ac_rfl
    refine (total_congr ?_).trans (eq.trans ?_)
    · intro l _
      simp only [g,v,Path.wt_rev,star_mul,star_star,sum_mul]
      exact sum_congr rfl fun j _ => by ac_rfl
    refine (total_congr ?_).trans ((center_total hg ξ o a w hw).trans ?_)
    · intro l _
      simp only [v,w,z,← starRingEnd_apply,map_sum,map_mul,starRingEnd_self_apply]
    · apply total_congr
      intro l _
      simp only [w,middle_apply,mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ac_rfl



set_option maxHeartbeats 800000 in
theorem anchored_frames (u : X → E) (ts : List (Node 𝕜 E)) {cs : List Center}
    (hne : cs ≠ []) :
    let G := frameTrace (ts.map Node.shape) cs
    ∃ x y, ∃ r : Path 𝕜 E x y, r.bounded G.n ∧ r.cover 0 G.n ∧
      r.len+1 = G.n + cs.count .pin ∧
      cs.count .pin ≤ count r + (if y = 0 then 1 else 0) ∧
      ∀ ξ : Mask X, ∀ o : X, ∀ b : X → X → 𝕜,
      total ξ o G (fun l => r.wt u l * b (l x) (l y)) =
      ∑ i, ∑ j, pieces (rowMatrix u ts ξ) (gramBlock u) ξ o cs i j * b i j := by
  let trees := ts.map Node.shape
  have rt : Open u (forest trees) (rowMatrix u ts) := row_open u ts
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    let G := frameTrace trees cs
    let F := frameTrace trees (a::cs)
    have hg : Good 0 G := (frameTrace_spec trees cs).1
    obtain ⟨i,j,p,hp,hc,hl,hpin,he⟩ := anchored_path rt a hg
    obtain ⟨_,hn,_,_⟩ := oneFrame_spec (forest trees) a hg
    change F.n + _ = G.n + _ + 1 at hn
    change p.bounded F.n at hp
    change p.cover G.n F.n at hc
    change p.len = 2*(forest trees).symbols at hl
    by_cases hs : cs = []
    · subst cs
      refine ⟨i,j,p,hp,hc,?_,?_,?_⟩
      · change p.len+1 = F.n + _
        have : G.n = 0 := rfl
        cases a <;> simp at hn ⊢ <;> omega
      · cases a <;> simp at hpin ⊢; omega
      · intro ξ o b
        have eq := he ξ o (fun _ => b) (fun _ _ _ => rfl)
        rw [pieces]
        simpa only [G,frameTrace,total,draw,product,List.map_nil,List.prod_nil,
          RCLike.ofReal_one,one_mul] using eq
    obtain ⟨x,y,q,hq,hqc,hql,hpin',he'⟩ := ih hs
    have hle : G.n ≤ F.n := by split at hn <;> omega
    change q.bounded G.n at hq
    change q.len+1 = G.n + _ at hql
    let d := unitSlot 𝕜 E
    refine ⟨i,y,(p.cat (.one j x d)).cat q,?_,?_,?_,?_,?_⟩
    · refine (hp.cat ?_).cat (hq.mono hle)
      intro z hz
      rcases hz with rfl|rfl
      · exact hp _ p.right
      · exact (hq _ q.left).trans hle
    · intro z hz hz'
      rcases le_or_gt z G.n with h|h
      · exact .inr (hqc _ hz h)
      · exact .inl (.inl (hc _ h hz'))
    · change p.len+1+q.len+1 = F.n + _
      cases a <;> simp at hn ⊢ <;> omega
    · rw [count,count,count]
      cases a <;> simp at hpin ⊢ <;> omega
    · intro ξ o b
      let z := fun (l : Lab X) i j =>
        d.kernel u j (l x) * b i (l y) * q.wt u l
      have hz : Dep G.n z := by
        intro l m h
        unfold z
        rw [h _ (hq _ q.left),h _ (hq _ q.right),
          show q.wt u l = q.wt u m from Path.wt_dep u hq h]
      let M := middle (rowMatrix u ts ξ) ξ o a
      let R := gramBlock (𝕜 := 𝕜) u
      let v := fun u' v' => ∑ i, ∑ j, M i j * (R j u' * b i v')
      refine (total_congr ?_).trans ((he ξ o z hz).trans
        ((total_congr ?_).trans ((he' ξ o v).trans ?_)))
      · intro l _
        dsimp only [Path.wt,z]
        ac_rfl
      · intro l _
        dsimp only [z,v,M,R,gramBlock,d]
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ac_rfl
      · have eq : pieces (rowMatrix u ts ξ) R ξ o (a::cs) =
            M * R * pieces (rowMatrix u ts ξ) R ξ o cs := by
          cases cs
          · contradiction
          · rw [pieces]
        rw [eq]
        exact bridge_sum M R _ b

theorem anchored_expansion (u : X → E) (ts : List (Node 𝕜 E)) {cs : List Center}
    (hne : cs ≠ []) :
    let G := frameTrace (ts.map Node.shape) cs
    ∃ w : Word 𝕜 E X G, w.length = G.n + cs.count .pin ∧ cs.count .pin ≤ hits w ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      Matrix.trace (blocks (rowMatrix u ts ξ) (gramBlock u) ξ o cs) =
        WordSum (frameTrace_spec (ts.map Node.shape) cs).1 u w ξ o := by
  obtain ⟨x,y,r,hr,hc,hl,hpin,he⟩ := anchored_frames u ts hne
  let p := r.cat (.one y x (unitSlot 𝕜 E))
  have hp : p.bounded (frameTrace (ts.map Node.shape) cs).n := by
    refine hr.cat ?_
    intro i hi
    rcases hi with rfl|rfl
    · exact hr _ r.right
    · exact hr _ r.left
  obtain ⟨w,hw,hw',hcov,hres⟩ := anchored_closed_sum (frameTrace_spec (ts.map Node.shape) cs).1 u p
    hp (fun i hi h => .inl (hc i hi h)) (Nat.succ_pos _)
  refine ⟨w,hw.trans hl,hpin.trans hw',hcov,?_⟩
  intro ξ o
  refine Eq.trans ?_ (hres ξ o)
  rw [← pieces_blocks _ _ _ _ hne]
  refine Eq.trans ?_ (he ξ o (fun i j => (gramBlock (𝕜 := 𝕜) u) j i)).symm
  simp [Matrix.trace,Matrix.mul_apply]


end Fast.Sharp
