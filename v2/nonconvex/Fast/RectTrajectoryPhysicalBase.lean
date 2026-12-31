import Fast.RectCorePower
import Fast.RectCostInitial

/-!
# Rectangular iteration on physical data only

The starting factors have width zero. Each iteration uses the realized
physical sample, the stored factors, and a physical fresh draw.
Only the scalar precision parameter c is dimension-dependent.
-/

open Fast.Recovery Fast.Numerics Fast.Rect
open Fast.Gaussian (Draw Seed)
noncomputable section
namespace Fast.RectTrajectory

variable {a b r : ℕ}

def start (a b r : ℕ) : RectCost.Factors a b r :=
  ⟨0,0,0,(State.initial b r).iso,Nat.zero_le _⟩

def physicalStep (c : ℕ) (p : ℝ) (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    (z : RectCost.Factors a b r) (k : ℕ) (g : Draw b r) : RectCost.Factors a b r :=
  let t := Windows.step (RectCost.initialPhysical p Ω B) k
  RectCore.step c t (t⁻¹ • RectCost.input Ω p B z) (Gaussian.block g) z.W

def physical (r c : ℕ) (p : ℝ) (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    (y : Seed b r) : ℕ → RectCost.Factors a b r
  | 0 => start a b r
  | k+1 => physicalStep c p Ω B (physical r c p Ω B y k) k (y k)

def readout (z : RectCost.Factors a b r) : ArrayM a b := WithLp.toLp 2 (RectCost.entry z)

end Fast.RectTrajectory
