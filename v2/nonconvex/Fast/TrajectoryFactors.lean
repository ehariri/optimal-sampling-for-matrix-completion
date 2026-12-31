import Fast.TrajectoryChoice

/-!
# A two-factor implementation of the trajectory

Only two rectangular factors of the current estimate need to be retained.
Multiplying the corrected input uses these factors and a residual supported
on the observations. After the width test, the new left factor is formed
by applying the filtered operator to a thin block. The full estimate is
only a readout. The simulation is exact for every draw and every mask.
-/

open Fast.Recovery Fast.Numerics Fast.Gaussian ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.Trajectory

variable {n r c : ℕ}

structure Pair (n r : ℕ) where
  l : ℕ
  L : Block n l
  W : Block n l
  iso : Ortho W
  width : l ≤ r

namespace Pair

def zero (n r : ℕ) : Pair n r :=
  ⟨0, 0, 0, (State.initial n r).iso, Nat.zero_le _⟩

def state (z : Pair n r) : State n r where
  X := Comparison.entries (z.L.comp (z.W†))
  l := z.l
  W := z.W
  iso := z.iso
  width := z.width
  support := by
    have hz := congrArg (fun Z : Block n z.l => Z†) z.iso.exact
    simp only [adjoint_comp,off_adjoint,map_zero] at hz
    rw [Comparison.action_entries,comp_assoc,hz,comp_zero]

theorem state_zero : (zero n r).state = State.initial n r := by
  have he : Comparison.entries ((0 : Block n 0).comp ((0 : Block n 0)†)) = 0 := by
    apply Comparison.action_injective
    rw [Comparison.action_entries,zero_comp]
    simpa only [sub_self] using (action_sub (0 : Mat n) 0).symm
  unfold zero state
  dsimp only
  simp only [he]
  rfl

def residual (Ω : Finset (Entry n)) (B : Mat n) (z : Pair n r) : Mat n :=
  WithLp.toLp 2 fun e => if e ∈ Ω then
    B e - z.L ((z.W†) (EuclideanSpace.single e.2 1)) e.1 else 0

def input (Ω : Finset (Entry n)) (p : ℝ) (B : Mat n) (z : Pair n r) : Sq n :=
  z.L.comp (z.W†) + (1/p : ℝ) • action (residual Ω B z)

theorem input_eq (Ω : Finset (Entry n)) (p : ℝ) (B : Mat n) (z : Pair n r) :
    input Ω p B z = corrected Ω p B z.state := by
  have hl : leftFactor z.state = z.L := by
    change (action (Comparison.entries (z.L.comp (z.W†)))).comp z.W = _
    rw [Comparison.action_entries,comp_assoc,z.iso.gram,comp_id]
  unfold input corrected sparse entry
  simp only [hl]
  rfl

/-- The basis tests are the same as in the numerical procedure.
On acceptance, apply the compressed filter to the retained right frame. -/
def next {s : State n r} {Y : Sq n} {g : Draw n r} (u : Computation s Y c g)
    (h : Setup n r c) (a : ℝ) : Pair n r :=
  if ht : (u.leftBasis h).width ≤ r ∧ (u.rightBasis h).width ≤ r then
    ⟨(u.rightBasis h).width,
      a • (onto (u.leftBasis h).Q).comp ((u.raw h).comp (u.rightBasis h).Q),
      (u.rightBasis h).Q, (u.rightBasis h).iso, ht.2⟩
  else zero n r

private theorem ext_state (s t : State n r) (hl : s.l = t.l) (hw : HEq s.W t.W)
    (hx : s.X = t.X) : s = t := by
  cases s
  cases t
  dsimp only at *
  subst_vars
  congr

set_option maxRecDepth 4000 in
theorem state_next {s : State n r} {Y : Sq n} {g : Draw n r}
    (u : Computation s Y c g) (h : Setup n r c) (a : ℝ) :
    (next u h a).state = u.next h a := by
  unfold next Computation.next
  split
  · refine ext_state _ _ ?_ ?_ ?_
    · rfl
    · exact HEq.rfl
    change Comparison.entries ((a • (onto (u.leftBasis h).Q).comp
        ((u.raw h).comp (u.rightBasis h).Q)).comp ((u.rightBasis h).Q†)) =
      Comparison.entries (a • (onto (u.leftBasis h).Q).comp ((u.raw h).comp
        (onto (u.rightBasis h).Q)))
    rw [smul_comp,comp_assoc,comp_assoc]
    rfl
  · exact state_zero

variable [NeZero n]

def advance (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (k : ℕ) (z : Pair n r × Draw n r) : Pair n r :=
  let a := Windows.step (initial p (observe Ω B)) k
  let Y := a⁻¹ • input Ω p B z.1
  next (choose z.1.state Y z.2) h a

theorem state_advance (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (k : ℕ) (s : Pair n r) (g : Draw n r) :
    (advance p h choose Ω B k (s,g)).state =
      Trajectory.advance p h choose Ω B k (s.state,g) := by
  unfold advance
  rw [input_eq]
  exact state_next _ _ _

def program (p : ℝ) (h : Setup n r c) (choose : Choice n r c) :
    Quantized.Program n r (Pair n r) where
  init _ _ := zero n r
  estimate z := z.state.X
  zero _ _ := by rw [state_zero]; rfl
  update := advance p h choose

theorem simulate (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (y : Seed n r) (k : ℕ) :
    ((program p h choose).state Ω B y k).state = (ofChoice p h choose).state Ω B y k := by
  induction k with
  | zero => exact state_zero
  | succ k ih =>
    rw [Quantized.Program.state, Quantized.Program.state]
    exact (state_advance p h choose Ω B k _ _).trans
      (congrArg (fun s => Trajectory.advance p h choose Ω B k (s,y k)) ih)

theorem output_eq (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (y : Seed n r) :
    (program p h choose).output Ω B y = (ofChoice p h choose).output Ω B y := by
  funext k
  exact congrArg State.X (simulate p h choose Ω B y k)

end Pair
end Fast.Trajectory
