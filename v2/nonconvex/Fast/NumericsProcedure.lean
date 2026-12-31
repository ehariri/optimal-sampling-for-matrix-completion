import Fast.NumericsPivot
import Fast.ComputeQR
import Fast.NumericsImplementation
import Fast.LinearizationCore
import Fast.ComparisonOrdered

/-!
# Assembling the finite spectral procedure

The stored state has the current estimate and its right support. The
algorithm applies both powered blocks, takes a single thin basis, runs
the two pivot sequences and evaluates the scalar multipliers. The
leading, plus and middle singular spaces enter only in the proof of
the output specification.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Comparison
noncomputable section
namespace Fast.Numerics

variable {n r k c : ℕ} {g : Gaussian.Draw n r} {Y : Sq n}
    {M : MatrixCompletion.Mat n n}

/-- The dimension is sufficiently large for the two fixed Lipschitz
constants of the chosen scalar functions. -/
structure Setup (n r c : ℕ) : Prop where
  dimension : 4 ≤ n
  positive : 1 ≤ r
  rank : r ≤ n
  powers : n ≤ 2^c
  core : coreLip ≤ n
  filter : Spectral.kernelConstant ≤ n

structure State (n r : ℕ) where
  X : Mat n
  l : ℕ
  W : Block n l
  iso : Ortho W
  support : (action X).comp (off W) = 0
  width : l ≤ r

def State.initial (n r : ℕ) : State n r where
  X := 0
  l := 0
  W := 0
  iso := by
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, map_zero, norm_zero, norm_zero]
  support := by
    have h : action (0 : Mat n) = 0 := by
      simpa only [sub_self] using action_sub (0 : Mat n) 0
    rw [h, zero_comp]
  width := Nat.zero_le _

def sketchSpace (s : State n r) (Y : Sq n) (c : ℕ) (g : Gaussian.Draw n r) :=
  joint (powered Y c (Gaussian.block g)) (powered Y c s.W)

variable {s : State n r}

theorem sketch_width (d : Thin (sketchSpace s Y c g)) : d.width ≤ 2*r :=
  (joint_width d).trans (by have := s.width; omega)

/-- Both compressed inverse Grams are padded by the identity. Only their
active coordinates, at most 2r on each side, are rotated. -/
structure Computation (s : State n r) (Y : Sq n) (c : ℕ) (g : Gaussian.Draw n r) where
  basis : Thin (sketchSpace s Y c g)
  right : Pivot.Trace ((onto basis.Q).comp Y) (2*r) c
  left : Pivot.Trace (((onto basis.Q).comp Y)†) (2*r) c

namespace Computation
variable (u : Computation s Y c g) (h : Setup n r c)

private theorem rank_product {l b : ℕ} (U : Block n l) (V : Block l n) (hb : l ≤ b) :
    Module.finrank ℝ (LinearMap.range (U.comp V).toLinearMap) ≤ b := by
  have he : LinearMap.range (U.comp V).toLinearMap ≤ LinearMap.range U.toLinearMap :=
    LinearMap.range_comp_le_range V.toLinearMap U.toLinearMap
  refine (Submodule.finrank_mono he).trans ?_
  exact (show Module.finrank ℝ (LinearMap.range U.toLinearMap) ≤ l by
    simpa [Row,Fast.Transport.Vec] using U.toLinearMap.finrank_range_le).trans hb

/-- A total update from any deterministic implementation of the bounded
pivot traces. The thin basis is chosen from the powered column space. -/
def ofTraces (s : State n r) (Y : Sq n) (c : ℕ) (g : Gaussian.Draw n r)
    (build : ∀ (C : Sq n) (b c : ℕ),
      Module.finrank ℝ (LinearMap.range (C†).toLinearMap) ≤ b → Pivot.Trace C b c) :
    Computation s Y c g := by
  let d : Thin (sketchSpace s Y c g) := Thin.qrJoint
    (powered Y c (Gaussian.block g)) (powered Y c s.W)
  have hw := sketch_width d
  refine ⟨d, build _ (2*r) c ?_, build _ (2*r) c ?_⟩
  · rw [adjoint_comp, onto_adjoint, onto, ← comp_assoc]
    exact rank_product _ _ hw
  · rw [adjoint_adjoint, onto, comp_assoc]
    exact rank_product _ _ hw

def C := (onto u.basis.Q).comp Y

def jr (h : Setup n r c) : Jacobi u.C (1 / (n:ℝ)^100) :=
  u.right.jacobi (by have := h.positive; omega) (by have := h.dimension; omega) h.powers

def jl (h : Setup n r c) : Jacobi (u.C†) (1 / (n:ℝ)^100) :=
  u.left.jacobi (by have := h.positive; omega) (by have := h.dimension; omega) h.powers

def leftBasis (h : Setup n r c) :=
  Thin.qr (u.C.comp (u.jr h).screen.Q)

def rightBasis (h : Setup n r c) :=
  Thin.qr ((u.C†).comp (u.jl h).screen.Q)

def raw (h : Setup n r c) := u.C - (u.C.comp u.right.B).comp ((u.jr h).multiplier c)

def out (h : Setup n r c) :=
  (onto (u.leftBasis h).Q).comp ((u.raw h).comp (onto (u.rightBasis h).Q))

def core (h : Setup n r c) : Core u.C (Spectral.H u.C) (1/(n:ℝ)^100) coreLip :=
  Spectral.makeCore ((u.leftBasis h).support (u.jr h).screen rfl)
    ((u.rightBasis h).support (u.jl h).screen rfl)
    ((u.jr h).scalar (by have := h.dimension; omega) h.powers) rfl

theorem core_eq (h : Setup n r c) : (u.core h).out = u.out h := rfl

private theorem product_support {l : ℕ} {V : Block n l} (hv : Ortho V)
    (A B : Sq n) (a : ℝ) :
    (action (entries (a • (A.comp (B.comp (onto V)))))).comp (off V) = 0 := by
  have he : (onto V).comp (off V) = 0 := by
    have hx := congrArg (fun Z : Block n l => Z†) hv.exact
    simp only [adjoint_comp, off_adjoint, map_zero] at hx
    rw [onto, comp_assoc, hx, comp_zero]
  rw [action_entries, smul_comp, comp_assoc, comp_assoc, he, comp_zero, comp_zero]
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, zero_apply, smul_zero]

private def assemble {l : ℕ} {V : Block n l} (hv : Ortho V)
    (hl : l ≤ r) (A B : Sq n) (a : ℝ) : State n r :=
  ⟨entries (a • A.comp (B.comp (onto V))), l, V, hv, product_support hv A B a, hl⟩

/-- The width test is performed for every draw. A failed test returns
the initial state. -/
def next (h : Setup n r c) (a : ℝ) : State n r :=
  if hcut : (u.leftBasis h).width ≤ r ∧ (u.rightBasis h).width ≤ r then
    assemble (u.rightBasis h).iso hcut.2 (onto (u.leftBasis h).Q) (u.raw h) a
  else State.initial n r

private theorem middle_width {q : ℕ} (m : Middle Y q)
    (S : MatrixCompletion.CompactSVD M r)
    (he : ∀ x, ((Isometry.frame S.V)†) x = 0 → ‖Y x‖ ≤ 1/100 * ‖x‖) :
    q ≤ r := by
  have hu := overlap m.right (m.toBand.high m.floor) he (by norm_num)
  simpa [Row,Fast.Transport.Vec] using LinearMap.finrank_le_finrank_of_injective hu

private theorem support_width {q : ℕ} {H : Sq n} (hn : 4 ≤ n)
    (m : Middle Y q) (hq : q ≤ r) (d : Core Y H (1/(n:ℝ)^100) coreLip) :
    d.l ≤ r ∧ d.r ≤ r := by
  have hz := (leakage_precision (show 4 ≤ (n:ℝ) by exact_mod_cast hn)).1
  have hsmall : 23 * (1/(n:ℝ)^100) < 1 := by linarith only [hz]
  obtain ⟨hl,hr⟩ := d.leakage m hz
  exact ⟨(width_le d.leftSupport.iso (hl.trans_lt hsmall)).trans hq,
    (width_le d.rightSupport.iso (hr.trans_lt hsmall)).trans hq⟩

/-- At each admissible input the width test passes independently of
the success of the power start. -/
theorem widths {a : ℝ} {input : Mat n} (h : Setup n r c)
    (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hi : action input = a • Y) (he : op (input-Isometry.vector M) ≤ a/100) :
    (u.leftBasis h).width ≤ r ∧ (u.rightBasis h).width ≤ r := by
  let Z := a⁻¹ • action (Isometry.vector M)
  have hz : action (Isometry.vector M) = a • Z := (smul_inv_smul₀ ha.ne' _).symm
  have hy : ‖Y-Z‖ ≤ 1/100 := by
    rw [op, action_sub, hi, hz, ← _root_.smul_sub a Y Z, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha] at he
    apply le_of_mul_le_mul_left _ ha
    linarith only [he]
  obtain ⟨q,⟨m⟩⟩ := middle_exists u.C
  have hq : q ≤ r := by
    apply middle_width m S
    intro x hx
    have hh := (Y-Z).le_of_opNorm_le hy x
    rw [sub_apply, target_null S ha hz x hx, sub_zero] at hh
    exact (((onto u.basis.Q).le_of_opNorm_le u.basis.projection.small (Y x)).trans_eq
      (one_mul _)).trans hh
  exact support_width h.dimension m hq (u.core h)

set_option maxRecDepth 2000 in
theorem next_eq {a : ℝ} {input : Mat n} (h : Setup n r c)
    (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hi : action input = a • Y) (he : op (input-Isometry.vector M) ≤ a/100) :
    action (u.next h a).X = a • (u.core h).out := by
  rw [next, dif_pos (u.widths h S ha hi he)]
  exact action_entries (a • u.out h)

private theorem old_support (s : State n r) (a : ℝ) :
    (a⁻¹ • action s.X).comp (off s.W) = 0 := by
  rw [smul_comp, s.support]
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, zero_apply, smul_zero]

variable [NeZero n]

set_option maxRecDepth 2000 in
theorem calculation (h : Setup n r c)
    (S : MatrixCompletion.CompactSVD M r) (d : Run n)
    (ht : d.M = Isometry.vector M) (ha : 0 < d.scale (k+1))
    (hi : action (d.input k) = d.scale (k+1) • Y)
    (he : op (d.input k-d.M) ≤ d.scale (k+1)/100)
    (hf : d.F k (d.input k) = Spectral.filter (d.scale (k+1)) (d.input k))
    (hs : d.X k = s.X) (hx : d.X (k+1) = (u.next h (d.scale (k+1))).X) :
    Nonempty (Calculation d k c g) := by
  let a := d.scale (k+1)
  have hn : (4:ℝ) ≤ n := by exact_mod_cast h.dimension
  have hl : Spectral.kernelConstant * Real.sqrt n ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul h.filter (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by nlinarith only [hn]⟩)
      (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨b,hb⟩ := Ordered.leading_exists Y h.rank
  obtain ⟨q,⟨plus⟩⟩ := plus_exists Y
  obtain ⟨l,⟨middle⟩⟩ := middle_exists u.C
  refine ⟨⟨Y, a⁻¹ • action s.X, hi, ?_, onto u.basis.Q, u.basis.projection,
    Sketch.of_thin b hb s.iso (old_support s a) u.basis, Spectral.H, coreLip, (n:ℝ)^2,
    h.core, le_rfl, Spectral.H_laws hl, ?_, q, l, plus, middle, u.core h, ?_⟩⟩
  · rw [hs, smul_inv_smul₀ ha.ne']
  · rw [hf]
    exact Spectral.filter_target ha hi
  · rw [ht] at he
    rw [hx]
    exact u.next_eq h S ha hi he

end Computation
end Fast.Numerics
