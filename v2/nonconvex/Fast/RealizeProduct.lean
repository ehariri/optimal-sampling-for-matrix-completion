import Fast.RealizeShape
import Fast.DuhamelWord

/-!
# Splitting a word at its last active slot

The suffix contains only masked children. It is stored in reverse
order as their adjoints. The left arm keeps the original order,
including all the earlier optional slots. This produces a fixed
decorated node for the entire mask space.
-/

noncomputable section
namespace Fast.Expansion
open Coefficients
open scoped Classical Matrix
variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype X]

def slotKernel (u : X → E) : Option (Slot 𝕜 E) → Matrix X X 𝕜
  | none => 1
  | some d => d.kernel u

def Node.prepend (d : Option (Slot 𝕜 E)) (s : Node 𝕜 E) : Node 𝕜 E → Node 𝕜 E
  | .node l a r => .node (.cons d s l) a r

theorem Node.prepend_shape (d : Option (Slot 𝕜 E)) (s t : Node 𝕜 E)
    {cs : Shape} (h : t.semantic = .cons cs .nil) :
    (Node.prepend d s t).semantic = .cons (s.semantic.append cs) .nil := by
  cases t with
  | node l a r =>
    simp only [semantic,shape,Shape.realTree,Shape.cons.injEq,and_true] at h
    rw [← h]
    simp only [prepend,semantic,shape,Branch.shape,Shape.realTree,Shape.realSide,
      Shape.append_assoc]

theorem Node.prepend_inner (d : Option (Slot 𝕜 E)) (s t : Node 𝕜 E) (u : X → E) (ξ : Mask X) :
    (Node.prepend d s t).inner u ξ = slotKernel u d * s.mat u ξ * t.inner u ξ := by
  cases t
  cases d <;> simp [prepend,inner,Branch.mat,mat,slotKernel,Matrix.mul_assoc]

theorem inactive_word (u : X → E) (ξ : Mask X) {q : ℕ} (b : Fin q → Node 𝕜 E)
    (D : Fin (q+1) → Option (Slot 𝕜 E)) (hn : ∀ i, D i = none) :
    Duhamel.word q (fun i => slotKernel u (D i)) (fun i => (b i).mat u ξ) =
      rowMatrix u (List.ofFn b) ξ := by
  induction q with
  | zero => simp [Duhamel.word,rowMatrix,hn,slotKernel]
  | succ q ih =>
    rw [Duhamel.word,hn,slotKernel,Matrix.one_mul]
    have he := ih (Fin.tail b) (Fin.tail D) (fun i => hn i.succ)
    rw [show Fin.tail (fun i => slotKernel u (D i)) = (fun i => slotKernel u (Fin.tail D i))
      from rfl, show Fin.tail (fun i => (b i).mat u ξ) = (fun i => (Fin.tail b i).mat u ξ)
      from rfl,he,List.ofFn_succ]
    rfl

variable [FiniteDimensional 𝕜 E]

def outward (ts : List (Node 𝕜 E)) (r : Branch 𝕜 E) : Branch 𝕜 E :=
  ts.foldl (fun a t => .cons none t.dual a) r

theorem outward_shape (ts : List (Node 𝕜 E)) (r : Branch 𝕜 E) :
    Shape.realSide (outward ts r).shape =
      (semanticFrame ts).mirror.append (Shape.realSide r.shape) := by
  induction ts generalizing r with
  | nil => rfl
  | cons t ts ih =>
    change Shape.realSide (outward ts (.cons none t.dual r)).shape = _
    rw [ih,Branch.shape,Shape.realSide,semanticFrame_cons,Shape.mirror_append,Shape.append_assoc]
    rw [← Node.semantic_dual]

theorem outward_mat (u : X → E) (ξ : Mask X) (ts : List (Node 𝕜 E)) (r : Branch 𝕜 E) :
    (outward ts r).mat u ξ = (rowMatrix u ts ξ)ᴴ * r.mat u ξ := by
  induction ts generalizing r with
  | nil => simp [outward,rowMatrix]
  | cons t ts ih =>
    change (outward ts (.cons none t.dual r)).mat u ξ = _
    rw [ih]
    change _ * (t.dual.mat u ξ * r.mat u ξ) = _
    simp [rowMatrix,Matrix.mul_assoc]


theorem at_first (d : Slot 𝕜 E) (ts : List (Node 𝕜 E)) :
    ∃ t : Node 𝕜 E, t.semantic = .cons (semanticFrame ts) .nil ∧
      ∀ (u : X → E) (ξ : Mask X), t.inner u ξ = d.kernel u * rowMatrix u ts ξ := by
  refine ⟨.node .nil d (outward ts .nil),?_,?_⟩
  · simp [Node.semantic,Node.shape,Shape.realTree,outward_shape,Branch.shape,Shape.realSide,
      Shape.append]
  · intro u ξ
    simp [Node.inner,outward_mat,Branch.mat]

omit [FiniteDimensional 𝕜 E] in
theorem first_active {q : ℕ} (D : Fin (q+2) → Option (Slot 𝕜 E))
    (ha : ∃ i, (D i).isSome = true) (hn : ¬ ∃ i, (Fin.tail D i).isSome = true) :
    (∃ d, D 0 = some d) ∧ ∀ i, Fin.tail D i = none := by
  constructor
  · obtain ⟨i,hi⟩ := ha
    cases i using Fin.cases with
    | zero =>
      cases h : D 0 with
      | none => simp [h] at hi
      | some d => exact ⟨d,rfl⟩
    | succ i => exact (hn ⟨i,hi⟩).elim
  · intro i
    cases h : Fin.tail D i with
    | none => rfl
    | some d => exact (hn ⟨i,by rw [h];rfl⟩).elim

theorem realize_optional {q : ℕ} (b : Fin q → Node 𝕜 E)
    (D : Fin (q+1) → Option (Slot 𝕜 E)) (ha : ∃ i, (D i).isSome = true) :
    ∃ t : Node 𝕜 E, t.semantic = .cons (semanticFrame (List.ofFn b)) .nil ∧
      ∀ (u : X → E) (ξ : Mask X), t.inner u ξ =
        Duhamel.word q (fun i => slotKernel u (D i)) (fun i => (b i).mat u ξ) := by
  induction q with
  | zero =>
    obtain ⟨i,hi⟩ := ha
    rw [Fin.eq_zero i] at hi
    cases h : D 0 with
    | none => simp [h] at hi
    | some d =>
      obtain ⟨t,hs,hm⟩ := at_first (X := X) d (List.ofFn b)
      exact ⟨t,hs,fun u ξ => by simp [hm,Duhamel.word,h,slotKernel,rowMatrix]⟩
  | succ q ih =>
    by_cases he : ∃ i, (Fin.tail D i).isSome = true
    · obtain ⟨t,hs,hm⟩ := ih (Fin.tail b) (Fin.tail D) he
      refine ⟨Node.prepend (D 0) (b 0) t,?_,fun u ξ => ?_⟩
      · rw [Node.prepend_shape _ _ _ hs,List.ofFn_succ,semanticFrame_cons]
        rfl
      · rw [Node.prepend_inner,hm,Duhamel.word]
        rfl
    · obtain ⟨⟨d,hd⟩,hn⟩ := first_active D ha he
      obtain ⟨t,hs,hm⟩ := at_first (X := X) d (List.ofFn b)
      refine ⟨t,hs,fun u ξ => ?_⟩
      rw [hm,Duhamel.word,hd,slotKernel]
      have hi := inactive_word u ξ (Fin.tail b) (Fin.tail D) hn
      rw [List.ofFn_succ,Matrix.mul_assoc]
      exact congrArg (fun Z => d.kernel u * ((b 0).mat u ξ * Z)) hi.symm

end Fast.Expansion

