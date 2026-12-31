import Fast.TraceGraph
import Fast.MaskAverage
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Summing the new symbols of a trace

The fixed label is attached to symbol zero. Free symbols are drawn in
allocation order. A test function on all earlier labels is kept throughout
so different subexpressions need no probabilistic independence.
-/
noncomputable section
namespace Fast.Expansion
open TraceGraph Finset
open scoped Classical
variable {X : Type} {𝕜 : Type} [RCLike 𝕜]

abbrev Lab (X : Type) := ℕ → X

def Same (n : ℕ) (a b : Lab X) : Prop := ∀ i ≤ n, a i = b i

def Dep {Y : Type*} (n : ℕ) (f : Lab X → Y) :=
  ∀ ⦃a b⦄, Same n a b → f a = f b

theorem Same.mono {a b : Lab X} {m n : ℕ} (h : Same n a b) (hle : m ≤ n) :
    Same m a b := fun i hi => h i (hi.trans hle)

theorem same_put (a : Lab X) (n : ℕ) (x : X) : Same n (Function.update a (n+1) x) a :=
  fun _ h => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le h)) _ _

/-- Deterministic symmetric multiplier. This permits arbitrary dependence
between the two orientations, with zero on forbidden entries. -/
structure Mask (X : Type) where
  val : X → X → ℝ
  symm : ∀ x y, val x y = val y x

def scale (ξ : Mask X) (x y : X) : 𝕜 := (ξ.val x y : 𝕜)

def product (ξ : Mask X) (G : Graph) (a : Lab X) : ℝ :=
  (G.edges.map fun e => ξ.val (a e.x) (a e.y)).prod

theorem product_dep {ξ : Mask X} {G : Graph} {c : ℕ} (hg : Graph.Good c G) :
    Dep G.n (product ξ G) := by
  intro a b h
  unfold product
  congr 1
  exact List.map_congr_left fun e he => by
    rw [h e.x (hg.bound e he).1,h e.y (hg.bound e he).2]

variable [Fintype X]

def draw (o : X) : ℕ → (Lab X → 𝕜) → 𝕜
  | 0,f => f (fun _ => o)
  | n+1,f => draw o n (fun a => ∑ x, f (Function.update a (n+1) x))

def total (ξ : Mask X) (o : X) (G : Graph) (f : Lab X → 𝕜) : 𝕜 :=
  draw o G.n fun a => (product ξ G a : 𝕜) * f a

theorem total_congr {ξ : Mask X} {o : X} {G : Graph} {f g : Lab X → 𝕜}
    (h : ∀ a, a 0 = o → f a = g a) : total ξ o G f = total ξ o G g := by
  have step (n : ℕ) (u v : Lab X → 𝕜) (hs : ∀ a, a 0 = o → u a = v a) :
      draw o n u = draw o n v := by
    induction n generalizing u v with
    | zero => exact hs _ rfl
    | succ n ih =>
      rw [draw,draw]
      exact ih _ _ (fun a ha => sum_congr rfl fun x _ => hs _ (by simp [ha]))
  exact step G.n _ _ (fun a ha => by rw [h a ha])

theorem total_star (ξ : Mask X) (o : X) (G : Graph) (f : Lab X → 𝕜) :
    star (total ξ o G f) = total ξ o G (fun a => star (f a)) := by
  have step (n : ℕ) (u : Lab X → 𝕜) :
      star (draw o n u) = draw o n (fun a => star (u a)) := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => simp only [draw,ih,← starRingEnd_apply,map_sum]
  unfold total
  rw [step]
  simp [mul_comm]


theorem total_fresh (ξ : Mask X) (o : X) {c : ℕ} {G : Graph} (hg : Graph.Good c G)
    (f : Lab X → 𝕜) :
    total ξ o G.fresh f =
      total ξ o G (fun a => ∑ x, f (Function.update a (G.n+1) x)) := by
  change draw o (G.n+1) (fun a => (product ξ G a : 𝕜)*f a) = _
  rw [draw,total]
  congr 1
  funext a
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [product_dep hg (same_put a G.n x)]

theorem total_grow (ξ : Mask X) (o : X) {c x : ℕ} {G : Graph} (hg : Graph.Good c G)
    (hx : x ≤ G.n) (b : Bool) (f : Lab X → 𝕜) :
    total ξ o (G.grow x b) f =
      total ξ o G (fun a => ∑ z, scale ξ (a x) z * f (Function.update a (G.n+1) z)) := by
  change draw o (G.n+1) (fun a => ((ξ.val (a x) (a (G.n+1)) * product ξ G a : ℝ) : 𝕜)*f a) = _
  rw [draw,total]
  congr 1
  funext a
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [product_dep hg (same_put a G.n z),same_put a G.n z x hx,Function.update_self,
    RCLike.ofReal_mul]
  unfold scale
  ac_rfl


def initial (n : ℕ) (a : Lab X) : Fin (n+1) → X := fun i => a i

theorem draw_eq (o : X) (n : ℕ) (f : (Fin (n+1) → X) → 𝕜) :
    draw o n (fun a => f (initial n a)) =
      ∑ a : Fin (n+1) → X, if a 0 = o then f a else 0 := by
  induction n with
  | zero =>
    let e : X ≃ (Fin 1 → X) := ⟨fun x _ => x,fun a => a 0,fun _ => rfl, fun a =>
      funext fun i => congrArg a (Subsingleton.elim _ _)⟩
    rw [← e.sum_comp]
    simp [e,draw]
    rfl
  | succ n ih =>
    rw [draw, ← (Fin.snocEquiv (fun _ : Fin (n+1+1) => X)).sum_comp, Fintype.sum_prod_type,
      sum_comm]
    let g : (Fin (n+1) → X) → 𝕜 := fun a =>
      ∑ x : X, f (Fin.snoc (α := fun _ => X) a x)
    have hg (a : Lab X) (x : X) :
        initial (n+1) (Function.update a (n+1) x) =
          Fin.snoc (α := fun _ => X) (initial n a) x := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [initial]
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact same_put a n x i (by omega)
    simp_rw [hg]
    rw [ih g]
    apply sum_congr rfl
    intro a _
    have hz (x : X) : (Fin.snoc (α := fun _ : Fin (n+1+1) => X) a x) 0 = a 0 :=
      Fin.snoc_castSucc _ _ 0
    by_cases ha : a 0 = o <;> simp [g,Fin.snocEquiv_apply,hz,ha]
    rfl

omit [Fintype X] in
theorem product_eq (ξ : Mask X) (G : Graph) (a : Lab X) :
    product ξ G a = ∏ i : Fin G.s, ξ.val (a (G.edge i).x) (a (G.edge i).y) := by
  let f (e : Edge) := ξ.val (a e.x) (a e.y)
  have eq : G.edges.map f = List.ofFn (fun i : Fin G.s => f (G.edge i)) := by
    change _ = List.ofFn (f ∘ G.edges.get)
    rw [← List.map_ofFn,List.ofFn_get]
  exact (congrArg List.prod eq).trans List.prod_ofFn

end Fast.Expansion

