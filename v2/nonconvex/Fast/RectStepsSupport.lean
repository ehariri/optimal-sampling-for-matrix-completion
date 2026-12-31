import Fast.RectSteps
import Fast.RectQRBlock

/-!
# Propagation of physical support

The correction vanishes away from the original rectangle. The
powered sketch, compressed matrix, and both selected bases inherit
the same row or column support. This is unconditional, including when
the numerical width cut fails or the starting scale vanishes.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect
open Fast.Gaussian (Draw Seed)
open ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c : ℕ} {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N}
    {z : Pair N r} {s : State N r} {Y : Sq N} {g : Draw N r}

theorem onMatrix_of_entries {X : Mat N}
    (h : ∀ e ∉ Set.range (pair u v), X e = 0) : OnMatrix u v (action X) := by
  constructor
  · intro x i hi
    have hz : ((action X)†) (EuclideanSpace.single i 1) = 0 := by
      rw [action_row]
      ext j
      exact h (i,j) (fun ⟨e,he⟩ => hi ⟨e.1,congrArg Prod.fst he⟩)
    have he := (adjoint_inner_left (action X) x (EuclideanSpace.single i 1)).symm
    simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,hz,inner_zero_left] using he
  · intro x j hj
    have hz : action X (EuclideanSpace.single j 1) = 0 := by
      rw [action_col]
      ext i
      exact h (i,j) (fun ⟨e,he⟩ => hj ⟨e.2,congrArg Prod.snd he⟩)
    have he := adjoint_inner_right (action X) (EuclideanSpace.single j 1) x
    simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,hz,inner_zero_left] using he

theorem OnPair.input (hz : OnPair u v z) (p : ℝ) {Ω : Finset (Entry N)}
    {B : Mat N} {X : ArrayM a b} (hb : observe Ω B = pad u v X) :
    OnMatrix u v (Pair.input Ω p B z) := by
  rw [Pair.input_eq,corrected_eq,correction,hb,← hz.padding,observe_pad]
  apply onMatrix_of_entries
  intro e he
  simp [pad_outside u v _ he]

theorem OnMatrix.sketch (hy : OnMatrix u v Y) (d : Computation s Y c g) :
    OnRows u d.basis.Q :=
  RectQR.Computation.basis_support d hy.1

theorem OnMatrix.compressed (hy : OnMatrix u v Y) (d : Computation s Y c g) :
    OnMatrix u v d.C :=
  ⟨RectQR.Computation.core_support d hy.1,RectQR.Computation.core_adjoint_support d hy.2⟩

theorem OnMatrix.next (hy : OnMatrix u v Y) (d : Computation s Y c g)
    (h : Setup N r c) (t : ℝ) : OnPair u v (Pair.next d h t) := by
  have hl : OnRows u (d.leftBasis h).Q := RectQR.Computation.left_support d h hy.1
  have hr : OnRows v (d.rightBasis h).Q := RectQR.Computation.right_support d h hy.2
  unfold Pair.next
  split
  · exact ⟨((hl.comp _).comp _).smul _,hr⟩
  · exact OnPair.zero _ _

variable [NeZero N]

theorem OnPair.advance (hz : OnPair u v z) (p : ℝ) (h : Setup N r c)
    {Ω : Finset (Entry N)} {B : Mat N} {X : ArrayM a b}
    (hb : observe Ω B = pad u v X) (k : ℕ) (g : Draw N r) :
    OnPair u v (Pair.advance p h (choices N r c) Ω B k (z,g)) := by
  let t := Windows.step (initial p (observe Ω B)) k
  let Y := t⁻¹ • Pair.input Ω p B z
  exact ((hz.input p hb).smul t⁻¹).next (choices N r c z.state Y g) h t

theorem stored_support (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N)
    (p : ℝ) (h : Setup N r c) (Ω : Finset (Entry N)) {B : Mat N} {X : ArrayM a b}
    (hb : observe Ω B = pad u v X) (y : Seed N r) (k : ℕ) :
    OnPair u v ((factoredProgram p h).state Ω B y k) := by
  induction k with
  | zero => exact OnPair.zero _ _
  | succ k ih =>
    rw [Quantized.Program.state]
    exact ih.advance p h hb k (y k)

end Fast.RectTrajectory
