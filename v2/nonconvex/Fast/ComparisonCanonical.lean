import Fast.ComparisonCFC
import Fast.ComparisonPlus
import Fast.WindowsDiagonal

/-!
# Constructing the reference process and linearization

The raw data here specify a target, one mask, scalar parameters and
the sequence returned by the implementation. Every auxiliary trajectory
in Recovery.Run is defined in this file, including its projection space.
The only additional analysis data are the multilinear Taylor maps at
each positive scale. They do not enter the correction of the iterates.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Windows ContinuousLinearMap
open Fast.Comparison.Spectral
open scoped RealInnerProductSpace
noncomputable section
namespace Fast.Comparison.Canonical

variable {n q l K : ℕ} {C α : ℝ}

/-- A full Taylor family indexed by the scale, not by observations. -/
abbrev Jets (n : ℕ) := ℝ → ∀ q : ℕ, Sq (2*n)[×q]→L[ℝ] Sq (2*n)

/-- The normalized, centered filter. -/
def centered (M : MatrixCompletion.Mat n n) (a : ℝ) (Z : Sq (2*n)) :=
  a⁻¹ • double n (Spectral.filter a (vector M + (upperRight n).extract (a • Z)) - vector M)

/-- Real Taylor estimates independent of the realized observation mask.
Only directions in the real dilation space are required. -/
structure Taylor (M : MatrixCompletion.Mat n n) (Q : Jets n)
    (K : ℕ) (C α : ℝ) : Prop where
  bound : ∀ a, 0 < a → TermBound K C α (Q a)
  remainder : ∀ a, 0 < a → ∀ Z ∈ LinearMap.range (double n),
    ‖centered M a Z - full (Q a) K Z‖ ≤
      C^(K+2) * ((K+1).factorial : ℝ)^α * ‖Z‖^(K+1)

/-- The concrete coefficient array for any initial scale. It can be
studied simultaneously on the deterministic list of candidate scales. -/
def array (M : MatrixCompletion.Mat n n) (p : ℝ) (Q : Jets n) (K : ℕ)
    (Ω : Finset (Entry n)) (a : ℝ) : ℕ → Fin K → Sq (2*n)
  | 0 => fun i => double n (if i.val = 0 then (step a 0)⁻¹ • (-perturbation Ω p (vector M))
      else 0)
  | k+1 => fun i => double n ((2:ℝ) • perturbation Ω p ((upperRight n).extract
      (composed (Q (step a k)) (array M p Q K Ω a k) i.val)))

theorem array_mem (M : MatrixCompletion.Mat n n) (p : ℝ) (Q : Jets n) (K : ℕ)
    (Ω : Finset (Entry n)) (a : ℝ) (k : ℕ) (i : Fin K) :
    array M p Q K Ω a k i ∈ LinearMap.range (double n) := by
  cases k <;> rw [array] <;> exact LinearMap.mem_range_self _ _

theorem scale_action (a : ℝ) (X : Mat n) : action (a • X) = a • action X := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change ⟪a • row X i, z⟫ = a * ⟪row X i, z⟫
  exact real_inner_smul_left _ _ _

def tangentAt (U : Numerics.Block n q) (V : Numerics.Block n l) :
    Submodule ℝ (Mat n) where
  carrier := {X | normal U V X = 0}
  zero_mem' := by
    change normal U V 0 = 0
    apply action_injective
    have h₀ : action (0 : Mat n) = 0 := by simpa using action_sub (0 : Mat n) 0
    rw [normal, action_entries, h₀, zero_comp, comp_zero]
  add_mem' := by
    intro X Z hX hZ
    change normal U V X = 0 at hX
    change normal U V Z = 0 at hZ
    have he : action (X+Z) = action X + action Z := by
      rw [← sub_eq_iff_eq_add, ← action_sub, add_sub_cancel_right]
    change normal U V (X+Z) = 0
    rw [← show normal U V X + normal U V Z = 0 by rw [hX,hZ,zero_add]]
    unfold normal entries
    rw [he, add_comp, comp_add, map_add]
  smul_mem' := by
    intro a X hX
    change normal U V X = 0 at hX
    change normal U V (a • X) = 0
    rw [← show a • normal U V X = 0 by rw [hX,smul_zero]]
    unfold normal entries
    rw [scale_action, smul_comp, comp_smul, map_smul]

def width (Y : Sq n) : ℕ := Classical.choose (plus_exists Y)
def selected (Y : Sq n) : Plus Y (width Y) :=
  Classical.choice (Classical.choose_spec (plus_exists Y))

def linear (a : ℝ) (X : Mat n) : Mat n →ₗ[ℝ] Mat n where
  toFun Z := dividedDifference (eigensystem X) a Z
  map_add' Y Z := by
    have he : dil (Y+Z) = dil Y + dil Z := by
      rw [← sub_eq_iff_eq_add, ← dil_sub, add_sub_cancel_right]
    rw [dividedDifference, he, map_add, map_add]; rfl
  map_smul' c Y := by
    have he : dil (c • Y) = c • dil Y := by
      ext i j
      cases i <;> cases j <;> simp [dil]
    rw [dividedDifference, he, map_smul, map_smul]; rfl

/-- Fixed problem and candidate trajectory. These fields contain no
comparison sequence or linearization data. -/
structure Input (n : ℕ) where
  Ω : Finset (Entry n)
  p : ℝ
  M : MatrixCompletion.Mat n n
  r : ℕ
  S : MatrixCompletion.CompactSVD M r
  μ : ℝ
  δ : ℝ
  η : ℝ
  X : ℕ → Mat n

namespace Input
variable [NeZero n] (i : Input n) (Q : Jets n) (K : ℕ)

def start := initial i.p (observe i.Ω (vector i.M))

def process : Process n K (Row (2*n)) where
  b := upperRight n
  B := array i.M i.p Q K i.Ω i.start
  Q k := Q (step i.start k)

def value (k : ℕ) := atOne ((i.process Q K).B k)
def input (k : ℕ) := vector i.M + step i.start k • (upperRight n).extract (i.value Q K k)
def normalized (k : ℕ) := action ((step i.start k)⁻¹ • i.input Q K k)
def reference : ℕ → Mat n
  | 0 => 0
  | k+1 => Spectral.filter (step i.start k) (i.input Q K k)

/-- This is an analysis record. The original estimate sequence and
the sparse correction are independent of Q and K. -/
def run : Run n where
  Ω := i.Ω
  p := i.p
  M := vector i.M
  r := i.r
  m := Real.sqrt (i.μ*i.r/n)
  δ := i.δ
  η := 25*i.η
  ρ := 1/(n:ℝ)^20
  b := 1/(n:ℝ)^18
  C := 2*kernelConstant
  T := Isometry.tangent i.S
  U k := let u := selected (i.normalized Q K k)
         tangentAt u.U u.V
  X := i.X
  A := i.reference Q K
  u := i.input Q K
  F k := Spectral.filter (step i.start k)
  L k := linear (step i.start k) (i.input Q K k)

theorem correction_eq (k : ℕ) : (i.run Q K).input k =
    correction i.Ω i.p (observe i.Ω (vector i.M)) (i.X k) := rfl

theorem value_mem (k : ℕ) : i.value Q K k ∈ LinearMap.range (double n) :=
  (LinearMap.range (double n)).sum_mem (t := Finset.univ) fun j _ =>
    array_mem i.M i.p Q K i.Ω i.start k j

theorem double_value (k : ℕ) :
    double n ((upperRight n).extract (i.value Q K k)) = i.value Q K k := by
  obtain ⟨X,he⟩ := i.value_mem Q K k
  rw [← he,extract_double]

theorem positive (g : Geometry i.S i.μ i.p i.δ i.Ω) : 0 < i.start :=
  (norm_pos_iff.mpr g.nonzero).trans_le g.initial.2.1

theorem symmetrized (ha : 0 < i.start) (k : ℕ) :
    symm (i.normalized Q K k) =
      (step i.start k)⁻¹ • dilation i.M + i.value Q K k := by
  rw [normalized, ← double_symm, map_smul, input, map_add, map_smul, i.double_value,
    smul_add, inv_smul_smul₀ (step_pos ha k).ne']
  rfl

/-- The singular block exists by diagonalizing the Gram operator. -/
def model (ha : 0 < i.start) (k : ℕ) :
    Model (i.run Q K) i.M ((i.process Q K).B k) k where
  Y := i.normalized Q K k
  normalized := by
    change action (i.input Q K k) = step i.start k • i.normalized Q K k
    rw [normalized, scale_action, smul_inv_smul₀ (step_pos ha k).ne']
  symmetrized := i.symmetrized Q K ha k
  q := width (i.normalized Q K k)
  plus := selected (i.normalized Q K k)
  space _ := Iff.rfl
  A := eigensystem
  input := eigensystem_base
  response := eigensystem_output (step_pos ha k)
  differential _ := rfl

theorem expansion (ha : 0 < i.start) (hk : 0 < K) (ht : Taylor i.M Q K C α) :
    (i.process Q K).Expansion (i.run Q K) C α where
  positive := hk
  zero := rfl
  input _ := rfl
  output _ := rfl
  first j := by
    change step i.start 0 • (upperRight n).extract (array i.M i.p Q K i.Ω i.start 0 j) =
      if j.val = 0 then -perturbation i.Ω i.p (vector i.M) else 0
    rw [array, extract_double]
    split
    · rw [smul_inv_smul₀ (step_pos ha 0).ne']
    · rw [smul_zero]
  recursion k j := by
    change (upperRight n).extract (array i.M i.p Q K i.Ω i.start (k+1) j) = _
    rw [array, extract_double]
    rfl
  weights k := ht.bound _ (step_pos ha k)
  taylor k := by
    let a := step i.start k
    refine ⟨centered i.M a (i.value Q K k), ?_,
      ht.remainder a (step_pos ha k) _ (i.value_mem Q K k)⟩
    change Spectral.filter a (i.input Q K k) - vector i.M =
      a • (upperRight n).extract (centered i.M a (i.value Q K k))
    rw [centered, map_smul, extract_double, smul_inv_smul₀ (step_pos ha k).ne', map_smul]
    rfl

end Input

end Fast.Comparison.Canonical
