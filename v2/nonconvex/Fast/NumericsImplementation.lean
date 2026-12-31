import Fast.NumericsOccupied
import Fast.NumericsBounds
import Fast.ComparisonEvent

/-!
# The numerical implementation on the actual run

The data below consist of the two initial blocks, spectral coordinates
and small matrix routine for one algorithmic update. The proof derives a
successful comparison implementation at each local input, requiring a
Gaussian test only on the finite occupied list.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Comparison Fast.Isometry
noncomputable section
namespace Fast.Numerics

variable {n r k c K : ℕ} [NeZero n] {η μ C α : ℝ} {d : Run n}
    {g : Gaussian.Draw n r} {M : MatrixCompletion.Mat n n}

/-- Dimension and scalar tolerances shared by every step of the run. -/
structure Budget (d : Run n) (η : ℝ) : Prop where
  dimension : 4 ≤ n
  weight : ∀ i, |d.w i| ≤ Real.sqrt n
  leverage : 1 ≤ Real.sqrt n * d.m
  floor : 1 / (n:ℝ)^17 ≤ η
  frame : 25*η ≤ d.η
  tolerance : d.ρ = 1 / (n:ℝ)^20
  radius : d.b = 1 / (n:ℝ)^18

/-- The computation includes the ordered top-r input block for analysis
of the fresh Gaussian start. It does not need to evaluate that block. -/
structure Calculation (d : Run n) (k c : ℕ) (g : Gaussian.Draw n r) where
  Y : Sq n
  X : Sq n
  normalized : action (d.input k) = d.scale (k+1) • Y
  previous : action (d.X k) = d.scale (k+1) • X
  P : Sq n
  project : Projection P
  sketch : Sketch Y X P c g
  H : Sq n → Sq n
  κ : ℝ
  L : ℝ
  scalar_bound : κ ≤ n
  filter_bound : L ≤ (n:ℝ)^2
  laws : FilterLaws H L
  target : action (d.F k (d.input k)) = d.scale (k+1) • H Y
  q : ℕ
  l : ℕ
  plus : Plus Y q
  middle : Middle (P.comp Y) l
  core : Core (P.comp Y) (H (P.comp Y)) (1 / (n:ℝ)^100) κ
  product : action (d.X (k+1)) = d.scale (k+1) • core.out

namespace Calculation
variable (u : Calculation d k c g)

theorem implementation (b : Budget d η) (hc : n ≤ 2^c)
    (S : MatrixCompletion.CompactSVD M r) (ht : d.M = vector M) (ha : 0 < d.scale (k+1))
    (he : op (d.input k-d.M) ≤ d.scale (k+1)/100)
    (hx : op (d.X k-d.M) ≤ 6*d.scale (k+1))
    (hg : (∃ i, d.scale (k+1)/8 ≤ S.σ i ∧ S.σ i ≤ 16*d.scale (k+1)) →
      Gaussian.Good u.sketch.leading.V g) :
    Nonempty (Implementation d η k) := by
  have hn := b.dimension
  rw [ht] at he hx
  obtain ⟨start⟩ := u.sketch.start_physical u.plus S (by omega) hc ha u.normalized
    u.previous he hx hg
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith only [hn'])
  have h₂ : Real.sqrt n ≤ (n:ℝ) := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _, by nlinarith only [hn']⟩
  let t := paper_tolerances hn' h₁ h₂ b.weight b.leverage b.floor
    u.core.scalar.lip_nonneg u.scalar_bound u.filter_bound
  let tol : Tolerances n d.w d.m d.η d.ρ :=
    ⟨t.K,t.ε,t.Δ,t.τ,t.ζ,t.κ,t.L,t.test,t.weights,t.leverage,t.nonneg,t.screen,t.gap,
      t.budget.trans b.frame, by rw [b.tolerance]; exact t.accuracy⟩
  exact ⟨⟨tol,rfl,b.radius.symm,u.Y,u.normalized,u.P,u.project,u.H,u.laws,u.target,
    u.q,u.l,u.plus,start,u.middle,u.core,u.product⟩⟩

end Calculation

theorem Budget.of_parameters {S : MatrixCompletion.CompactSVD M d.r}
    (h : Parameters d S μ η C α K) (hG : Geometry S μ d.p d.δ d.Ω)
    (he : 1/(n:ℝ)^17 ≤ η) (hf : 25*η ≤ d.η) : Budget d η :=
  ⟨h.dimension, (h.tests hG).weight, (h.tests hG).coord, he, hf, h.tolerance, h.radius⟩

end Fast.Numerics
