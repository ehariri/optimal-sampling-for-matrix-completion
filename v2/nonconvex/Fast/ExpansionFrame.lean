import Fast.ExpansionTree
/-! ## Open frame paths, including every diagonal choice

A sampled diagonal can be expanded one position at a time. A plain
center gives the identity, a marked center gives a centered multiplier
from a specified anchor, and a pinned center gives the coordinate
projection. No multiplicities are suppressed. -/
noncomputable section
namespace Fast.Expansion
open TraceGraph TraceGraph.Graph Finset
open scoped Classical Matrix

variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def centerWeight (ξ : Mask X) (o : X) (a : Center) (i : X) : 𝕜 :=
  match a with
  | .pin => if i = o then 1 else 0
  | .plain => 1
  | .mark => scale ξ o i

variable [Fintype X]

theorem center_total {G : Graph} (hg : Good 0 G)
    (ξ : Mask X) (o : X) (a : Center) (f : Lab X → X → 𝕜) (hf : Dep G.n f) :
    total ξ o (a.start G) (fun l => f l (l (a.vertex G))) =
    total ξ o G (fun l => ∑ i, centerWeight ξ o a i * f l i) := by
  cases a with
  | pin =>
    apply total_congr
    intro l h
    simp [Center.vertex,h,centerWeight]
  | plain =>
    rw [Center.start,total_fresh ξ o hg]
    apply total_congr
    intro l _
    simp [Center.vertex,hf (same_put l G.n _),centerWeight]
  | mark =>
    rw [Center.start,total_grow ξ o hg (Nat.zero_le G.n)]
    apply total_congr
    intro l h
    simp [Center.vertex,h,hf (same_put l G.n _),centerWeight]

def middle (A : Matrix X X 𝕜) (ξ : Mask X) (o : X) (a : Center) : Matrix X X 𝕜 :=
  Aᴴ * Matrix.diagonal (centerWeight ξ o a) * A

theorem middle_apply (A : Matrix X X 𝕜) (ξ : Mask X) (o : X) (a : Center) (i j : X) :
    middle A ξ o a i j = ∑ z, centerWeight ξ o a z * star (A z i) * A z j := by
  simp [middle, Matrix.mul_apply,Matrix.diagonal_apply,mul_comm]

variable [FiniteDimensional 𝕜 E] {u : X → E} {A : Kernel X 𝕜} {f : Arm}

set_option maxHeartbeats 800000 in
theorem frame_path (h : Open u f A) (a : Center) {G : Graph} (hg : Good 0 G) :
    let F := oneFrame f a G
    ∃ x y, ∃ r : Path 𝕜 E x y, r.bounded F.n ∧ r.cover G.n F.n ∧ r.len = 2*f.symbols ∧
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
  refine ⟨x,y,p.rev.cat q,(hp.rev.mono hle'').cat hq,?_,?_,?_⟩
  · refine Path.cover.cat ?_ hqc
    intro j hj' htop
    by_cases hj0 : J.n < j
    · exact hpc.rev j hj0 htop
    · have eq : j = a.vertex G := by
        cases a <;> simp [J,Center.start,Center.vertex] at hj0 ⊢ <;> omega
      rw [eq]
      exact p.rev.right
  · rw [Path.len,Path.len_rev,hpl,hql,two_mul]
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


omit [FiniteDimensional 𝕜 E] in
theorem bridge_sum (A R B : Matrix X X 𝕜) (f : X → X → 𝕜) :
    (∑ u, ∑ v, B u v * (∑ i, ∑ j, A i j * (R j u * f i v))) =
    ∑ i, ∑ v, (A * R * B) i v * f i v := by
  simp only [Matrix.mul_apply,mul_sum,sum_mul]
  have h (u : X) :
      (∑ v, ∑ i, ∑ j, B u v * (A i j * (R j u * f i v))) =
      (∑ i, ∑ v, ∑ j, B u v * (A i j * (R j u * f i v))) := sum_comm
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun q _ => sum_congr rfl fun j _ => by ac_rfl

def gramBlock (u : X → E) : Matrix X X 𝕜 := (unitSlot 𝕜 E).kernel u

def pieces (A R : Matrix X X 𝕜) (ξ : Mask X) (o : X) : List Center → Matrix X X 𝕜
  | [] => 1
  | [a] => middle A ξ o a
  | a::b::cs => middle A ξ o a * R * pieces A R ξ o (b::cs)

def blocks (A R : Matrix X X 𝕜) (ξ : Mask X) (o : X) (cs : List Center) :=
  (cs.map (fun a => middle A ξ o a * R)).prod

theorem pieces_blocks (A R : Matrix X X 𝕜) (ξ : Mask X) (o : X) {cs : List Center}
    (hne : cs ≠ []) : pieces A R ξ o cs * R = blocks A R ξ o cs := by
  induction cs with
  | nil => contradiction
  | cons a tail ih =>
    cases tail with
    | nil => simp [pieces,blocks]
    | cons b tail =>
      rw [pieces,mul_assoc,ih (by simp)]
      rfl

set_option maxHeartbeats 800000 in
theorem many_frames (u : X → E) (ts : List (Node 𝕜 E)) {cs : List Center}
    (hne : cs ≠ []) :
    let G := frameTrace (ts.map Node.shape) cs
    ∃ x y, ∃ r : Path 𝕜 E x y, r.bounded G.n ∧ r.cover 0 G.n ∧
      r.len+1 = G.n + cs.count .pin ∧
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
    obtain ⟨i,j,p,hp,hc,hl,he⟩ := frame_path rt a hg
    obtain ⟨_,hn,_,_⟩ := oneFrame_spec (forest trees) a hg
    change F.n + _ = G.n + _ + 1 at hn
    change p.bounded F.n at hp
    change p.cover G.n F.n at hc
    change p.len = 2*(forest trees).symbols at hl
    by_cases hs : cs = []
    · subst cs
      refine ⟨i,j,p,hp,hc,?_,?_⟩
      · change p.len+1 = F.n + _
        have : G.n = 0 := rfl
        cases a <;> simp at hn ⊢ <;> omega
      · intro ξ o b
        have eq := he ξ o (fun _ => b) (fun _ _ _ => rfl)
        rw [pieces]
        simpa only [G,frameTrace,total,draw,product,List.map_nil,List.prod_nil,
          RCLike.ofReal_one,one_mul] using eq
    obtain ⟨x,y,q,hq,hqc,hql,he'⟩ := ih hs
    have hle : G.n ≤ F.n := by split at hn <;> omega
    change q.bounded G.n at hq
    change q.len+1 = G.n + _ at hql
    let d := unitSlot 𝕜 E
    refine ⟨i,y,(p.cat (.one j x d)).cat q,?_,?_,?_,?_⟩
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

theorem frame_expansion (u : X → E) (ts : List (Node 𝕜 E)) {cs : List Center}
    (hne : cs ≠ []) :
    let G := frameTrace (ts.map Node.shape) cs
    ∃ w : Word 𝕜 E X G, w.length = G.n + cs.count .pin ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      Matrix.trace (blocks (rowMatrix u ts ξ) (gramBlock u) ξ o cs) =
        WordSum (frameTrace_spec (ts.map Node.shape) cs).1 u w ξ o := by
  obtain ⟨x,y,r,hr,hc,hl,he⟩ := many_frames u ts hne
  let p := r.cat (.one y x (unitSlot 𝕜 E))
  have hp : p.bounded (frameTrace (ts.map Node.shape) cs).n := by
    refine hr.cat ?_
    intro i hi
    rcases hi with rfl|rfl
    · exact hr _ r.right
    · exact hr _ r.left
  obtain ⟨w,hw,hcov,hres⟩ := closed_sum (frameTrace_spec (ts.map Node.shape) cs).1 u p
    hp (fun i hi h => .inl (hc i hi h)) (Nat.succ_pos _)
  refine ⟨w,hw.trans hl,hcov,?_⟩
  intro ξ o
  refine Eq.trans ?_ (hres ξ o)
  rw [← pieces_blocks _ _ _ _ hne]
  refine Eq.trans ?_ (he ξ o (fun i j => (gramBlock (𝕜 := 𝕜) u) j i)).symm
  simp [Matrix.trace,Matrix.mul_apply]

end Fast.Expansion

