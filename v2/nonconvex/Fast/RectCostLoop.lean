import Fast.RectCostSparse
import Fast.RectRuntime
import Fast.RectStepsDraw

/-!
# Counted physical loops

Stream the sparse residual directly into each output column.
The same loop with its index projections exchanged computes the
transpose. Each record contributes one multiplication and one
addition. The power counter separates forward and transpose costs,
which can differ on a rectangle.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectRuntime
noncomputable section
namespace Fast.RectCost

variable {a b r q k N : ℕ}

/-- Low-rank products supply the initial accumulator. The sparse
coefficient in each record is shared across all subsequent scans. -/
def sweep (i : Fin a × Fin b → Fin N) (x : Fin a × Fin b → ℝ)
    (d : Fin a × Fin b → ℝ) : List (Fin a × Fin b) → Row N → Row N × ℕ
  | [], y => (y,0)
  | e :: es, y =>
    let z := sweep i x d es (y + (d e * x e) • EuclideanSpace.single (i e) 1)
    (z.1,z.2+2)

theorem sweep_spec (i : Fin a × Fin b → Fin N) (x : Fin a × Fin b → ℝ)
    (d : Fin a × Fin b → ℝ) (es : List (Fin a × Fin b)) (y : Row N) :
    sweep i x d es y =
      (y + (es.map fun e => (d e * x e) • EuclideanSpace.single (i e) (1:ℝ)).sum,
        es.length * 2) := by
  induction es generalizing y with
  | nil => simp [sweep]
  | cons e es ih => simp only [sweep,ih,List.map_cons,List.sum_cons,List.length_cons,
      add_assoc,Nat.succ_mul]

theorem sweep_count (i : Fin a × Fin b → Fin N) (x : Fin a × Fin b → ℝ)
    (d : Fin a × Fin b → ℝ) (Ω : Finset (Fin a × Fin b)) (y : Row N) :
    sweep i x d Ω.toList y =
      (y + ∑ e ∈ Ω, (d e * x e) • EuclideanSpace.single (i e) (1:ℝ), Ω.card * 2) := by
  rw [sweep_spec,← List.sum_toFinset _ Ω.nodup_toList,Finset.toList_toFinset,
    Finset.length_toList]

theorem forward (Ω : Finset (Fin a × Fin b)) (p s : ℝ)
    (M : ArrayM a b) (w : Factors a b r) (x : Row b) :
    let z := sweep Prod.fst (fun e => x e.2) (fun e => 1/p * err w M e)
      Ω.toList (w.L ((w.W†) x))
    (s • z.1,z.2) = ((s • input Ω p M w) x,Ω.card*2) := by
  simp only [sweep_count,smul_apply,input_apply]

theorem reverse (Ω : Finset (Fin a × Fin b)) (p s : ℝ)
    (M : ArrayM a b) (w : Factors a b r) (x : Row a) :
    let z := sweep Prod.snd (fun e => x e.1) (fun e => 1/p * err w M e)
      Ω.toList (w.W ((w.L†) x))
    (s • z.1,z.2) = (((s • input Ω p M w)†) x,Ω.card*2) := by
  simp only [sweep_count,map_smulₛₗ,conj_trivial,smul_apply,input_adjoint]

theorem rounded_entry (hn : 1 ≤ N) (y : Gaussian.Seed b r) (k : ℕ) (j : Fin r) (i : Fin b) :
    RectTrajectory.rounded N y k j i =
      let x := y k j i
      let c := Runtime.rounds N
      if max x (-x) ≤ (N:ℝ)^19 then
        (Runtime.halveLoop (x*(N:ℝ)^61) (80*c+2) (-(N:ℝ)^80) (2^(80*c+2))).1 / (N:ℝ)^61
      else 0 :=
  Runtime.rounded_entry (Runtime.rounds_cover hn) _

def countedPower (m j : ℕ) (T : Block a b) (Z : Block b q) : ℕ → Block a q × ℕ
  | 0 => (T.comp Z,block a b m j q)
  | k+1 =>
    let prev := countedPower m j T Z k
    (T.comp ((T†).comp prev.1),prev.2 + block b a m j q + block a b m j q)

theorem countedPower_spec (m j : ℕ) (T : Block a b) (Z : Block b q) (k : ℕ) :
    countedPower m j T Z k =
      (powerLoop T Z k, (k+1)*block a b m j q + k*block b a m j q) := by
  induction k with
  | zero => simp [countedPower,powerLoop]
  | succ k ih =>
    rw [countedPower,ih,powerLoop]
    exact Prod.ext rfl (by dsimp only; ring)

theorem block_add (a b m j q r : ℕ) :
    block a b m j q + block a b m j r = block a b m j (q+r) := by
  unfold block Runtime.dense
  ring

theorem block_mono {m j q' : ℕ} (hj : j ≤ r) (hq : q ≤ q') :
    block a b m j q ≤ block a b m r q' := by
  unfold block Runtime.dense
  gcongr

theorem joint_count (m : ℕ) (w : Factors a b r) (T : Block a b) (G : Block b r) (k : ℕ) :
    (countedPower m w.width T G k).2 + (countedPower m w.width T w.W k).2 ≤
      (k+1)*block a b m r (2*r) + k*block b a m r (2*r) := by
  have hw : r+w.width ≤ 2*r := by have := w.bound; omega
  rw [countedPower_spec,countedPower_spec]
  dsimp only
  rw [add_add_add_comm,← mul_add,← mul_add,block_add,block_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (block_mono w.bound hw))
    (Nat.mul_le_mul_left _ (block_mono w.bound hw))

end Fast.RectCost
