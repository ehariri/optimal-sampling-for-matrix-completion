import Fast.ExpansionPath

/-! Flatten a closed matrix path into the exact finite assignment sum. -/
noncomputable section
namespace Fast.Expansion
open TraceGraph Finset
open scoped Classical

variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {G : Graph} {c : ℕ}

def clamp (n i : ℕ) : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem clamp_eq {i n : ℕ} (h : i ≤ n) : clamp n i = ⟨i,Nat.lt_succ_of_le h⟩ :=
  Fin.ext (min_eq_left h)

abbrev Word (𝕜 E X : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (G : Graph) := List (Cycle.Visit 𝕜 E (Fin (G.n+1)) X)

def factors (hg : G.Good c) (ξ : Mask X) (a : Fin (G.n+1) → X) : ℝ :=
  ∏ i : Fin G.s, ξ.val (a ⟨_,Nat.lt_succ_of_le (hg.edge_bound i).1⟩)
    (a ⟨_,Nat.lt_succ_of_le (hg.edge_bound i).2⟩)

theorem factors_initial (hg : G.Good c) (ξ : Mask X) (a : Lab X) :
    factors hg ξ (initial G.n a) = product ξ G a := (product_eq ξ G a).symm

variable [Fintype X] [FiniteDimensional 𝕜 E]

def WordSum (hg : G.Good c) (u : X → E) (w : Word 𝕜 E X G) (ξ : Mask X) (o : X) : 𝕜 :=
  ∑ a : Fin (G.n+1) → X, if a 0 = o then
    factors hg ξ a • Cycle.coefficient (fun j => Cycle.gram 𝕜 (u j)) w a else 0

theorem closed_sum {x : ℕ} (hg : G.Good c) (u : X → E)
    (p : Path 𝕜 E x x) (hp : p.bounded G.n) (hc : p.cover 0 G.n)
    (hl : 0 < p.len) :
    ∃ w : Word 𝕜 E X G, w.length = p.len ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      total ξ o G (fun a => p.wt u a) = WordSum hg u w ξ o := by
  let r := clamp G.n
  refine ⟨p.visits r, Path.visits_length r p, ?_,?_⟩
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

end Fast.Expansion

