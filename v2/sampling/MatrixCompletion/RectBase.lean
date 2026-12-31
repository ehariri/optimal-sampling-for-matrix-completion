import MatrixCompletion.Foundations
import MatrixCompletion.SamplingDesign

/-! # Data for the rectangular minimax bounds -/

namespace MatrixCompletion.Minimax
noncomputable section

/-- Only the rate is capped. The incoherence parameter of the class stays μ. -/
def rectScale (n m r : ℕ) (μ : ℝ) : ℝ :=
  min (μ*r) (↑(min n m) : ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m)

def locIndex {r : ℕ} (j : Fin ((r+1)/2)) : Fin r := ⟨j.val, by omega⟩

/-- The first ⌈r/2⌉ columns are supported in disjoint blocks. -/
structure LocalizedFrame (d r : ℕ) (lev width : ℝ) where
  U : Mat d r
  gram : U.transpose * U = 1
  leverage : ∀ i, ∑ j, (U i j)^2 ≤ lev
  blocks : Fin ((r+1)/2) → Finset (Fin d)
  disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)
  size : ∀ i, ((blocks i).card : ℝ) ≤ width
  supp : ∀ i, ∀ a ∉ blocks i, U a (locIndex (r:=r) i) = 0

/-- Each group of rows of the long frame has its own independently flippable signs. -/
structure StackedFrame (L r : ℕ) where
  states : Type
  count : Fintype states
  inhabited : Nonempty states
  U : states → Mat L r
  gram : ∀ b, (U b).transpose * U b = 1
  leverage : ∀ b i, ∑ j, (U b i j)^2 ≤ (r:ℝ)/L
  blocks : Fin (L/r) → Fin ((r+1)/2) → Finset (Fin L)
  disj : ∀ i i' j j', (i,j) ≠ (i',j') → Disjoint (blocks i j) (blocks i' j')
  size : ∀ i j, (blocks i j).card ≤ 2
  flip : Fin (L/r) → Fin ((r+1)/2) → Equiv.Perm states
  ne : ∀ i j b, U b ≠ U (flip i j b)
  same : ∀ i j b a l, (a ∉ blocks i j ∨ l ≠ locIndex (r:=r) j) →
    U (flip i j b) a l = U b a l

def hitsAll {n m k : ℕ} (B : Fin k → Sample n m) (Ω : Sample n m) : Prop :=
  ¬ ∃ i, Disjoint Ω (B i)

theorem hitsAll_increasing {n m k : ℕ} (B : Fin k → Sample n m) :
    ∀ s t, s ⊆ t → hitsAll B s → hitsAll B t := by
  rintro s t sub hit ⟨i,miss⟩
  exact hit ⟨i,miss.mono_left sub⟩

/-- A finite family with one permutation of the inputs for each disjoint set of entries.
An observation outside the set cannot distinguish the permuted pair. -/
structure PairedInputs (n m : ℕ) where
  k : ℕ
  cells : Fin k → Sample n m
  states : Type
  count : Fintype states
  inhabited : Nonempty states
  matrix : states → Mat n m
  flip : Fin k → Equiv.Perm states
  ne : ∀ i b, matrix b ≠ matrix (flip i b)
  same : ∀ i b, ∀ x ∉ cells i, matrix (flip i b) x.1 x.2 = matrix b x.1 x.2
  disj : ∀ i j, i ≠ j → Disjoint (cells i) (cells j)

/-- Additional geometric guarantees for the rectangular construction. -/
structure HiddenFamily (n m r : ℕ) (μ : ℝ) extends PairedInputs n m where
  admissible : ∀ b, ∃ S : CompactSVD (matrix b) r, Incoherent S μ ∧ ∀ j, S.σ j = 1
  size : ∀ i, ((cells i).card : ℝ) ≤ 4 * ↑(min n m) / min (μ*r) (↑(min n m) : ℝ)
  many : max n m ≤ 4*k

end
end MatrixCompletion.Minimax
