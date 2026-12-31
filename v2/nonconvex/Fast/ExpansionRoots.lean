import Fast.ExpansionKernel
/-! The boundary cycle supplies the parent multipliers for the root
occurrences. Its last edge returns to the first symbol. -/
noncomputable section
namespace Fast.Expansion
open TraceGraph TraceGraph.Graph Finset
open scoped Classical Matrix

variable {X 𝕜 : Type} [RCLike 𝕜]

def addr (k i : ℕ) := if i = 2*k then 1 else i+1

def orient (A : Matrix X X 𝕜) (i : ℕ) := if i % 2 = 0 then Aᴴ else A

def prefixWeight (A : Matrix X X 𝕜) (a : Lab X) : ℕ → 𝕜
  | 0 => 1
  | i+1 => prefixWeight A a i * orient A i (a (i+1)) (a (i+2))

def rootWeight (k : ℕ) (A : Matrix X X 𝕜) (a : Lab X) : ℕ → 𝕜
  | 0 => 1
  | i+1 => rootWeight k A a i * orient A i (a (addr k i)) (a (addr k (i+1)))

theorem before_close {k i : ℕ} (hi : i < 2*k) (A : Matrix X X 𝕜) (a : Lab X) :
    rootWeight k A a i = prefixWeight A a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rootWeight,prefixWeight,ih (by omega)]
    simp [addr,ne_of_lt hi,show i ≠ 2*k by omega]

theorem prefix_dep (i : ℕ) (A : Matrix X X 𝕜) :
    Dep (i+1) (fun a => prefixWeight A a i) := by
  intro a b h
  induction i with
  | zero => rfl
  | succ i ih =>
    dsimp only [prefixWeight]
    rw [h _ le_rfl,h _ (Nat.le_succ _)]
    exact congrArg (· * _) (ih (h.mono (Nat.le_succ _)))

theorem orient_mask (A : Kernel X 𝕜) (ξ : Mask X) (i : ℕ) (x y : X) :
    orient (masked A ξ) i x y = scale ξ x y * orient (A ξ) i x y := by
  unfold orient
  split
  · simp [masked,scale,ξ.symm y x,mul_comm]
  · rfl

variable [Fintype X]

def prodMatrix (M : Matrix X X 𝕜) : ℕ → Matrix X X 𝕜
 | 0 => 1
 | i+1 => prodMatrix M i * orient M i

theorem prod_even (M : Matrix X X 𝕜) (k : ℕ) :
    prodMatrix M (2*k) = (Mᴴ * M)^k := by
  induction k with
  | zero => simp [prodMatrix]
  | succ k ih =>
    rw [Nat.mul_succ,prodMatrix,prodMatrix,ih,pow_succ,mul_assoc]
    simp [orient]

theorem chain_eval (ξ : Mask X) (o : X) (t : Kernel X 𝕜) (b : Bool) (n : ℕ)
    (f : X → X → 𝕜) :
    total ξ o (chain b n) (fun a => prefixWeight (t ξ) a n * f (a 1) (a (n+1))) =
    ∑ i, ∑ j, prodMatrix (masked t ξ) n i j * f i j := by
  induction n generalizing f with
  | zero =>
    simp [chain,prefixWeight,total,draw,product,prodMatrix,Matrix.one_apply]
  | succ n ih =>
    obtain ⟨hg,hn,_⟩ := chain_spec b n
    rw [chain,total_grow ξ o hg hn.ge]
    let F := fun i j => ∑ k, orient (masked t ξ) n j k * f i k
    refine (total_congr ?_).trans ((ih F).trans ?_)
    · intro a _
      unfold F
      rw [hn,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [prefixWeight,show prefixWeight (t ξ) (Function.update a (n+1+1) z) n =
        prefixWeight (t ξ) a n from prefix_dep n _ (same_put a (n+1) z),
        same_put a (n+1) z _ le_rfl,Function.update_self,same_put a (n+1) z 1 (by omega),
        orient_mask]
      ac_rfl
    · apply sum_congr rfl
      intro i _
      simp only [F,prodMatrix,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]

theorem cycle_eval (ξ : Mask X) (o : X) (t : Kernel X 𝕜) {k : ℕ} (hk : 0 < k) :
    total ξ o (cycle k) (fun a => rootWeight k (t ξ) a (2*k)) =
    Matrix.trace (((masked t ξ)ᴴ * masked t ξ)^k) := by
  let n := 2*k-1
  have h : n+1 = 2*k := by unfold n; omega
  have hlt : n < 2*k := by omega
  let b := decide (2 ≤ k)
  let K := chain b n
  have hn : K.n = n+1 := (chain_spec b n).2.1
  let f := fun i j => orient (masked t ξ) n j i
  refine Eq.trans ?_ ((chain_eval ξ o t b n f).trans ?_)
  · change draw o K.n (fun a =>
      ((ξ.val (a K.n) (a 1) * product ξ K a : ℝ) : 𝕜) *
      rootWeight k (t ξ) a (2*k)) = _
    unfold total
    congr 1
    funext a
    have hw : rootWeight k (t ξ) a (2*k) =
        prefixWeight (t ξ) a n * orient (t ξ) n (a (n+1)) (a 1) := by
      conv_lhs => arg 4; rw [← h]
      rw [rootWeight,before_close hlt]
      simp [addr,ne_of_lt hlt,h]
    dsimp only [f]
    rw [hw,hn,orient_mask,RCLike.ofReal_mul]
    unfold scale K b
    ac_rfl
  · rw [← prod_even]
    have hm : prodMatrix (masked t ξ) (2*k) =
        prodMatrix (masked t ξ) n * orient (masked t ξ) n := by
      conv_lhs => arg 2; rw [← h]
      rw [prodMatrix]
    rw [hm,Matrix.trace]
    simp [Matrix.mul_apply,f]

end Fast.Expansion

