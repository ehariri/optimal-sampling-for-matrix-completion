import Fast.ExpansionSum
import Fast.Cycle

/-! A path carries an active contraction on each step. Vertices are symbol
ids, not their eventual physical labels. Concatenating paths uses the common
vertex once. Reading a path in reverse adjoints its operators. -/

noncomputable section
namespace Fast.Expansion
open TraceGraph Finset
open scoped InnerProductSpace Classical

variable {X : Type} {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

structure Slot (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  op : Module.End 𝕜 E
  bound : ∀ v, ‖op v‖ ≤ ‖v‖

def Slot.kernel (u : X → E) (d : Slot 𝕜 E) : Matrix X X 𝕜 :=
  Matrix.of fun i j => ⟪u i,d.op (u j)⟫_𝕜

def unitSlot (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    Slot 𝕜 E := ⟨1,fun _ => le_rfl⟩

inductive Path (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    ℕ → ℕ → Type where
  | nil (x : ℕ) : Path 𝕜 E x x
  | one (x y : ℕ) (d : Slot 𝕜 E) : Path 𝕜 E x y
  | cat {x y z} (p : Path 𝕜 E x y) (q : Path 𝕜 E y z) : Path 𝕜 E x z

namespace Path
variable {x y z m n i : ℕ}

def len : {x y : ℕ} → Path 𝕜 E x y → ℕ
  | _,_,.nil _ => 0
  | _,_,.one _ _ _ => 1
  | _,_,.cat p q => p.len + q.len

def hit : {x y : ℕ} → Path 𝕜 E x y → ℕ → Prop
  | _,_,.nil x,i => i = x
  | _,_,.one x y _,i => i = x ∨ i = y
  | _,_,.cat p q,i => p.hit i ∨ q.hit i

def bounded (p : Path 𝕜 E x y) (n : ℕ) : Prop := ∀ i, p.hit i → i ≤ n

def cover (p : Path 𝕜 E x y) (m n : ℕ) : Prop := ∀ i, m < i → i ≤ n → p.hit i

def wt (u : X → E) (a : Lab X) : {x y : ℕ} → Path 𝕜 E x y → 𝕜
  | _,_,.nil _ => 1
  | _,_,.one x y d => d.kernel u (a x) (a y)
  | _,_,.cat p q => p.wt u a * q.wt u a

theorem left (p : Path 𝕜 E x y) : p.hit x := by
  induction p with
  | nil => rfl
  | one => exact .inl rfl
  | cat p q hp _ => exact .inl hp

theorem right (p : Path 𝕜 E x y) : p.hit y := by
  induction p with
  | nil => rfl
  | one => exact .inr rfl
  | cat p q _ hq => exact .inr hq

theorem bounded.mono {p : Path 𝕜 E x y} (h : p.bounded m) (hle : m ≤ n) : p.bounded n :=
  fun j hj => (h j hj).trans hle

theorem bounded.cat {p : Path 𝕜 E x y} {q : Path 𝕜 E y z}
    (hp : p.bounded n) (hq : q.bounded n) : (p.cat q).bounded n :=
  fun j hj => Or.elim hj (hp j) (hq j)

theorem cover.cat {p : Path 𝕜 E x y} {q : Path 𝕜 E y z}
    (hp : p.cover m i) (hq : q.cover i n) : (p.cat q).cover m n := by
  intro j hj hj'
  rcases le_or_gt j i with h|h
  · exact .inl (hp _ hj h)
  · exact .inr (hq _ h hj')

theorem wt_dep (u : X → E) {p : Path 𝕜 E x y} (hp : p.bounded n) :
    Dep n (fun a => p.wt u a) := by
  intro a b hab
  induction p with
  | nil => rfl
  | one x y d =>
    simp only [wt]
    rw [hab x (hp _ (.inl rfl)),hab y (hp _ (.inr rfl))]
  | cat p q ih jh =>
    exact congrArg₂ (· * ·) (ih (fun i hi => hp i (.inl hi))) (jh (fun i hi => hp i (.inr hi)))

variable [FiniteDimensional 𝕜 E]

def dual (d : Slot 𝕜 E) : Slot 𝕜 E := by
  refine ⟨LinearMap.adjoint d.op,?_⟩
  intro u
  let v := LinearMap.adjoint d.op u
  have h : ‖v‖^2 ≤ ‖u‖*‖v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    change RCLike.re ⟪LinearMap.adjoint d.op u, v⟫_𝕜 ≤ _
    rw [LinearMap.adjoint_inner_left]
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (d.bound _) (norm_nonneg _)))
  change ‖v‖ ≤ _
  nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - ‖v‖)]

def rev : {x y : ℕ} → Path 𝕜 E x y → Path 𝕜 E y x
  | _,_,.nil x => .nil x
  | _,_,.one x y d => .one y x (dual d)
  | _,_,.cat p q => q.rev.cat p.rev

@[simp] theorem len_rev (p : Path 𝕜 E x y) : p.rev.len = p.len := by
  induction p <;> simp_all [rev,len,Nat.add_comm]

@[simp] theorem hit_rev (p : Path 𝕜 E x y) (i : ℕ) : p.rev.hit i ↔ p.hit i := by
  induction p <;> simp_all [rev,hit,or_comm]

theorem bounded.rev {p : Path 𝕜 E x y} (h : p.bounded n) : p.rev.bounded n :=
  fun j hj => h j ((hit_rev _ _).mp hj)

theorem cover.rev {p : Path 𝕜 E x y} (h : p.cover m n) : p.rev.cover m n :=
  fun j hj hj' => (hit_rev _ j).mpr (h _ hj hj')

@[simp] theorem wt_rev (u : X → E) (a : Lab X) (p : Path 𝕜 E x y) :
    p.rev.wt u a = star (p.wt u a) := by
  induction p with
  | nil => simp [wt,rev]
  | one x y d =>
    change ⟪u (a y), LinearMap.adjoint d.op (u (a x))⟫_𝕜 = star ⟪u (a x),d.op (u (a y))⟫_𝕜
    rw [LinearMap.adjoint_inner_right, ← starRingEnd_apply, inner_conj_symm]
  | cat p q ih jh => simp only [rev,wt,ih,jh,star_mul]

omit [FiniteDimensional 𝕜 E] in
def visits {I : Type} (r : ℕ → I) : {x y : ℕ} → Path 𝕜 E x y → List (Cycle.Visit 𝕜 E I X)
  | _,_,.nil _ => []
  | _,_,.one x _ d => [.free (r x) d.op d.bound]
  | _,_,.cat p q => p.visits r ++ q.visits r


section Words
omit [FiniteDimensional 𝕜 E]
variable {I : Type} (r : ℕ → I)
local notation "Word" => List (Cycle.Visit 𝕜 E I X)

@[simp] theorem visits_length (p : Path 𝕜 E x y) :
    (p.visits r (X := X)).length = p.len := by
  induction p <;> simp_all [visits,len]

theorem first_or_empty (p : Path 𝕜 E x y) :
    (p.len = 0 ∧ x = y) ∨ ∃ d : Slot 𝕜 E, ∃ w : Word,
      p.visits r = Cycle.Visit.free (r x) d.op d.bound :: w := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | one _ _ d => exact .inr ⟨d,[],rfl⟩
  | cat p q ih jh =>
    rcases ih with ⟨h,rfl⟩|⟨d,w,hw⟩
    · have hnil : p.visits r (X := X) = [] := by simp [← List.length_eq_zero_iff,h]
      simp only [visits,hnil,List.nil_append,len,h,zero_add]
      exact jh
    · exact .inr ⟨d,w ++ q.visits r,by rw [visits,hw]; rfl⟩

variable [DecidableEq I]

theorem support_cat (v w : Word) : Cycle.support (v ++ w) = Cycle.support v ∪ Cycle.support w := by
  induction v with
  | nil => simp [Cycle.support]
  | cons t v ih =>
    cases t <;> simp [Cycle.support,ih]
    ext
    simp [or_assoc]

theorem hit_support (p : Path 𝕜 E x y) (j : ℕ) (hj : p.hit j) :
    r j ∈ Cycle.support (p.visits r (X := X)) ∨ j = y := by
  induction p with
  | nil => exact .inr hj
  | one x y d =>
    rcases hj with rfl|h
    · exact .inl (by simp [visits,Cycle.support])
    · exact .inr h
  | cat p q ih jh =>
    rw [visits,support_cat,mem_union]
    have hr : q.hit j → r j ∈ Cycle.support (q.visits r (X := X)) ∨ _ := jh
    rcases hj with h|h
    · rcases ih h with h'|rfl
      · exact .inl (.inl h')
      · exact (hr q.left).imp_left Or.inr
    · exact (hr h).imp_left Or.inr

omit [DecidableEq I] in
theorem concat_product (u : X → E) (a : I → X) (p : Path 𝕜 E x y)
    (w : Word) (v : X) (h : Cycle.firstLabel a v w = a (r y)) :
    Cycle.firstLabel a v (p.visits r ++ w) = a (r x) ∧
    Cycle.edgeProduct u a v (p.visits r ++ w) = p.wt u (a ∘ r) * Cycle.edgeProduct u a v w := by
  induction p generalizing w with
  | nil => exact ⟨h,(one_mul _).symm⟩
  | one x y d =>
    refine ⟨rfl,?_⟩
    simp only [visits,List.cons_append,List.nil_append,Cycle.edgeProduct,h]
    rfl
  | cat p q ih jh =>
    obtain ⟨h₁,h₂⟩ := jh w h
    obtain ⟨h₃,h₄⟩ := ih _ h₁
    rw [visits,List.append_assoc]
    exact ⟨h₃,by rw [h₄,h₂,wt,mul_assoc]⟩

end Words

theorem closed {I : Type} [Fintype I] (u : X → E) (r : ℕ → I)
    (a : I → X) (p : Path 𝕜 E x x) (hne : 0 < p.len) :
    Cycle.coefficient (fun j => Cycle.gram 𝕜 (u j)) (p.visits r) a =
    p.wt u (a ∘ r) := by
  have h := (concat_product r u a p [] (a (r x)) rfl).2
  rw [List.append_nil,show Cycle.edgeProduct (𝕜 := 𝕜) u a (a (r x)) [] = 1 from rfl,mul_one] at h
  rcases first_or_empty (X := X) r p with ⟨h0,_⟩|⟨d,w,hw⟩
  · omega
  · rw [hw,Cycle.coefficient_gram]
    rw [hw] at h
    exact h
end Path
end Fast.Expansion

