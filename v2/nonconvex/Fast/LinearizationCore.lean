import Fast.LinearizationFilter
import Fast.ComparisonPlus
import Fast.NumericsJacobi

/-!
# Compatibility of the square-matrix filter and the compressed numerical core

The right and left half-columns of the symmetric dilation give tight
frames. They need not be orthogonal bases. The same calculation on
either frame identifies the support of the attenuated operator and
the functional calculus of the inverse Gram operator.
-/

open Fast.Transport
open Fast.Recovery Fast.Numerics Fast.Gevrey Fast.Isometry ContinuousLinearMap
open scoped Matrix Matrix.Norms.Frobenius InnerProduct RealInnerProductSpace
noncomputable section
namespace Fast.Comparison.Spectral
variable {n q : ℕ} {a : ℝ} {X : Mat n} {Y : Sq n}
variable {k : ℕ} {G : Sq n} {ζ κ : ℝ}

/-- A spanning family of Gram eigenvectors, together with the normalized
response on each one. Zero eigenvalues and zero vectors are harmless. -/
structure ResponseFrame (Y G : Sq n) where
  x : Idx n → Row n
  r : Idx n → ℝ
  pos : ∀ j, 0 ≤ r j
  reconstruction : ∀ w, ∑ j, ⟪x j,w⟫ • x j = w
  gram : ∀ j, (Y†) (Y (x j)) = r j ^ 2 • x j
  response : ∀ j, G (x j) = ψ (r j - 1) • Y (x j)

private def basis (Y : Sq n) := eigensystem (entries Y)

private theorem pair (Y : Sq n) (j : Idx n) :
    Y (secondPart (basis Y) j) = (basis Y).d j • firstPart (basis Y) j ∧
    (Y†) (firstPart (basis Y) j) = (basis Y).d j • secondPart (basis Y) j := by
  have he : diagonalizes (basis Y) (entries Y) (basis Y).d := (eigensystem_base _).symm
  simpa only [action_entries] using directions he j

private theorem response_pair (Y : Sq n) (j : Idx n) :
    H Y (secondPart (basis Y) j) = f ((basis Y).d j) • firstPart (basis Y) j ∧
    ((H Y)†) (firstPart (basis Y) j) = f ((basis Y).d j) • secondPart (basis Y) j := by
  have he : diagonalizes (basis Y) (filter 1 (entries Y)) (Gevrey.response 1 ∘ (basis Y).d) :=
    (eigensystem_output zero_lt_one _).symm
  simpa only [Function.comp_apply, Gevrey.response, div_one, one_mul, H] using directions he j

def frameRight (Y : Sq n) : ResponseFrame Y (H Y) where
  x := secondPart (basis Y)
  r := fun j => |(basis Y).d j|
  pos := fun _ => abs_nonneg _
  reconstruction := reconstruction _ Sum.inr_injective
  gram := by
    intro j
    rw [(pair Y j).1, map_smul, (pair Y j).2, smul_smul, sq_abs, sq]
  response := by
    intro j
    rw [(response_pair Y j).1, (pair Y j).1, Gevrey.f, smul_smul, mul_comm]

def frameLeft (Y : Sq n) : ResponseFrame (Y†) ((H Y)†) where
  x := firstPart (basis Y)
  r := fun j => |(basis Y).d j|
  pos := fun _ => abs_nonneg _
  reconstruction := reconstruction _ Sum.inl_injective
  gram := by
    intro j
    rw [adjoint_adjoint, (pair Y j).2, map_smul, (pair Y j).1, smul_smul, sq_abs, sq]
  response := by
    intro j
    rw [(response_pair Y j).2, (pair Y j).2, Gevrey.f, smul_smul, mul_comm]

private theorem gramInjective (g : Screen Y q ζ) :
    Function.Injective (ContinuousLinearMap.id ℝ (Row n) + (Y†).comp Y) := by
  let T := ContinuousLinearMap.id ℝ (Row n) + (Y†).comp Y
  have h : T.comp g.B = ContinuousLinearMap.id ℝ (Row n) := by
    rw [show T = _ from rfl, add_comp, id_comp, comp_assoc, g.inverse]
  change Function.Injective T.toLinearMap
  apply LinearMap.injective_iff_surjective.mpr
  intro x
  exact ⟨g.B x, show T (g.B x) = x by rw [← comp_apply, h, id_apply]⟩

theorem eigen_inverse (g : Screen Y q ζ) (v : Row n) (r : ℝ)
    (hv : (Y†) (Y v) = r^2 • v) :
    g.B v = (1+r^2)⁻¹ • v := by
  let T := ContinuousLinearMap.id ℝ (Row n) + (Y†).comp Y
  have h : T.comp g.B = ContinuousLinearMap.id ℝ (Row n) := by
    rw [show T = _ from rfl, add_comp, id_comp, comp_assoc, g.inverse]
  have hi : Function.Injective T := gramInjective g
  apply hi
  change T (g.B v) = T ((1+r^2)⁻¹ • v)
  have ht : T v = (1+r^2) • v := by
    rw [show T = _ from rfl, add_apply, id_apply, comp_apply, hv, add_smul, one_smul]
  rw [← comp_apply, h, id_apply, map_smul, ht, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]


/-- Even at a zero singular value the scalar identity holds for
the attenuation itself, since core(1) = 1. -/
theorem attenuation {r : ℝ} (hr : 0 ≤ r) :
    ψ (r - 1) = 1 - Gevrey.core ((1+r^2)⁻¹) * (1+r^2)⁻¹ := by
  rw [core_formula (by positivity), one_div, inv_inv, add_sub_cancel_left, Real.sqrt_sq hr]
  field_simp
  ring

namespace ResponseFrame

theorem exactFilter (e : ResponseFrame Y G) {g : Screen Y q ζ}
    (s : Scalar g κ) (hs : s.f = Gevrey.core) :
    G = Y - (Y.comp g.B).comp s.K := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← e.reconstruction v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := eigen_inverse g _ _ (e.gram j)
  rw [map_smul, map_smul, sub_apply, comp_apply, comp_apply, s.functional _ _ h, hs,
    map_smul, h, map_smul, map_smul, e.response, attenuation (e.pos j), sub_smul, one_smul,
    smul_smul]

variable (d : Selection Y 1 k)

def damping : Sq k := weight fun i => (1 + d.s i ^ 2)⁻¹
def attenuationMap : Numerics.Block k n := (weight fun i => ψ (d.s i - 1)).comp (d.V†)

theorem damping_bound : ‖damping d‖ ≤ 1/2 := by
  apply weight_bound (by norm_num)
  intro i
  rw [abs_of_pos (by positivity), ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [pow_le_pow_left₀ zero_le_one (d.low i) 2]

theorem attenuate_bound : ‖attenuationMap d‖ ≤ 1 := by
  unfold attenuationMap
  apply (right_bound d.iso.dual _).trans
  apply weight_bound zero_le_one
  intro i
  rw [abs_of_nonneg (psi_unit _).1]
  exact (psi_unit _).2

theorem eigen_damping (g : Screen Y q ζ) :
    g.B.comp d.V = d.V.comp (damping d) := by
  let T := ContinuousLinearMap.id ℝ (Row n) + (Y†).comp Y
  have h : T.comp g.B = ContinuousLinearMap.id ℝ (Row n) := by
    rw [show T = _ from rfl, add_comp, id_comp, comp_assoc, g.inverse]
  have hi : Function.Injective T := gramInjective g
  have ht : T.comp (g.B.comp d.V) = T.comp (d.V.comp (damping d)) := by
    rw [← comp_assoc, h, id_comp, ← comp_assoc, show T = _ from rfl, add_comp,
      id_comp, d.relation]
    have hw : damping d + ((weight d.s).comp (weight d.s)).comp (damping d) =
        ContinuousLinearMap.id ℝ (Row k) := by
      apply ContinuousLinearMap.ext
      intro x
      ext i
      rw [add_apply, comp_apply, comp_apply, id_apply]
      simp only [damping, PiLp.add_apply, weight_apply]
      field_simp
    rw [add_comp, comp_assoc, ← comp_add, hw, comp_id]
  apply ContinuousLinearMap.ext
  intro x
  apply hi
  exact congrArg (fun D : Numerics.Block n k => D x) ht

theorem attenuation_on_frame {v : Row n} {r : ℝ} (hr : 0 ≤ r)
    (hv : (Y†) (Y v) = r^2 • v) :
    attenuationMap d v = ψ (r-1) • (d.V†) v := by
  have hh := congrArg (fun A : Numerics.Block n k => A†) d.relation
  simp only [adjoint_comp, adjoint_adjoint, Selection.symmetric] at hh
  have he := congrArg (fun A : Numerics.Block k n => A v) hh
  simp only [comp_apply, hv, map_smul] at he
  ext i
  have hi := congrArg (fun x : Row k => x i) he
  simp only [PiLp.smul_apply, smul_eq_mul, weight_apply] at hi
  rw [attenuationMap, comp_apply, weight_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hz : (d.V†) v i = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [← mul_assoc, ← sq] at hi
    rw [(sq_eq_sq₀ hr (zero_le_one.trans (d.low i))).mp (mul_right_cancel₀ hz hi)]

theorem high_vector {v : Row n} {r : ℝ} (hr : 1 < r)
    (hv : (Y†) (Y v) = r^2 • v) :
    d.V ((d.V†) v) = v := by
  let u := d.band zero_lt_one
  let z := off d.V v
  have h : (Y†) (Y z) = r^2 • z := by
    change (Y†) ((Y.comp (off u.V)) v) = r^2 • off u.V v
    rw [u.reduce, comp_apply, ← comp_apply, u.reduce_adj, comp_apply, hv, map_smul]
  have hz := (Y.comp (off u.V)).le_of_opNorm_le
    (show ‖Y.comp (off u.V)‖ ≤ 1 by rw [u.right_low]; exact d.bound zero_lt_one) z
  rw [comp_apply, show off u.V z = z by
    change off u.V (off u.V v) = off u.V v
    rw [← comp_apply, off_idem u.right], one_mul] at hz
  have hs : r^2 * ‖z‖^2 ≤ ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← h, adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have he : z = 0 := by
    by_contra hn
    have he' : 1 < r^2 := one_lt_pow₀ hr (by decide)
    linarith only [hs, mul_lt_mul_of_pos_right he' (pow_pos (norm_pos_iff.mpr hn) 2)]
  exact (sub_eq_zero.mp (show v - d.V ((d.V†) v) = 0 from he)).symm

theorem supported (e : ResponseFrame Y G) : G = (Y.comp d.V).comp (attenuationMap d) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← e.reconstruction v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, e.response, comp_apply, attenuation_on_frame d (e.pos j) (e.gram j),
    comp_apply, map_smul, map_smul]
  rcases lt_or_ge 1 (e.r j) with hr|hr
  · rw [high_vector d hr (e.gram j)]
  · rw [psi_zero (sub_nonpos.mpr hr), zero_smul, zero_smul]

def active (e : ResponseFrame Y G) (g : Screen Y q ζ) : g.Active G where
  width := k
  V := d.V
  D := damping d
  M := attenuationMap d
  iso := d.iso
  eigen := eigen_damping d g
  upper := damping_bound d
  small := by
    change ‖Y.comp (off (d.band zero_lt_one).V)‖ ≤ _
    rw [Band.right_low]
    exact d.bound zero_lt_one
  attenuate := attenuate_bound d
  filter := supported d e

end ResponseFrame

def active {G : Sq n} (e : ResponseFrame Y G) (g : Screen Y q ζ) : g.Active G :=
  let hx := Selection.existence Y zero_lt_one
  let d := Classical.choice (Classical.choose_spec hx)
  e.active d g

theorem exactFilter {g : Screen Y q ζ} (s : Scalar g κ) (hs : s.f = Gevrey.core) :
    H Y = Y - (Y.comp g.B).comp s.K :=
  (frameRight Y).exactFilter s hs

/-- Assemble the padded core directly from two inverse Gram screens,
the two corrected thin bases, and the damped scalar computation. -/
def makeCore {l r l' r' : ℕ} {L : Numerics.Block n l} {R : Numerics.Block n r}
    {right : Screen Y r' ζ} {left : Screen (Y†) l' ζ}
    (hL : right.Support L) (hR : left.Support R) (s : Scalar right κ)
    (hs : s.f = Gevrey.core) : Core Y (H Y) ζ κ where
  l := l
  r := r
  l' := l'
  r' := r'
  L := L
  R := R
  rightGram := right
  leftGram := left
  leftSupport := hL
  rightSupport := hR
  leftActive := active (frameRight Y) right
  rightActive := active (frameLeft Y) left
  scalar := s
  exactFilter := exactFilter s hs

theorem core_accuracy {l r l' r' : ℕ} {L : Numerics.Block n l} {R : Numerics.Block n r}
    {right : Screen Y r' ζ} {left : Screen (Y†) l' ζ}
    (hL : right.Support L) (hR : left.Support R) (s : Scalar right κ)
    (hs : s.f = Gevrey.core) (hζ : ζ ≤ 1/200) :
    ‖(onto L).comp (s.raw.comp (onto R)) - H Y‖ ≤
      1/2 * (Real.sqrt n * (κ * ζ + ζ)) + 80 * ζ :=
  (makeCore hL hR s hs).accuracy hζ

end Fast.Comparison.Spectral
