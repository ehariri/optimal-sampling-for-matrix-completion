import Fast.Comparison
import Fast.NumericsFrame
import Fast.Isometry.Frames

/-!
# Tested coefficients give singular-frame estimates

The ordered products at each scale are tested on each side against
the unweighted map, each row or column of the sampling weights, and
each coordinate divided by the true leverage scale. Only the omitted
high degrees pay the norm of a test. The frame in the reference test
is a true frame; the eigenproblem may instead use the perturbed input.
-/

open Fast.Recovery Fast.Transport Fast.Numerics ContinuousLinearMap
noncomputable section
namespace Fast.Comparison

variable {n r q K : ℕ} {w : Entry n → ℝ} {b : Entry n ≃ Entry n}
    {B : Fin K → Sq (2*n)} {m η H Δ ε : ℝ} {T : Submodule ℝ (Mat n)}
    {W : Numerics.Block n r} {U : Numerics.Block n q}

theorem mass_smul {E F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (P : E →L[ℝ] F) (Z : E →L[ℝ] E) (V : R →L[ℝ] E) (j : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    Frames.mass (a • P) Z V j = a * Frames.mass P Z V j := by
  simp only [Frames.mass, smul_comp, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A single bound for the cost of every test, including the rescaled
coordinate tests. It suffices to choose H equal to the square root of n. -/
structure TestBudget (w : Entry n → ℝ) (m H η : ℝ) (K : ℕ) : Prop where
  one : 1 ≤ H
  weight : ∀ i, |w i| ≤ H
  coord : 1 ≤ H*m
  tail : H/2^K ≤ η
  small : η ≤ 1/3200

namespace TestBudget

theorem pos (h : TestBudget w m H η K) : 0 < H := zero_lt_one.trans_le h.one

theorem η_pos (h : TestBudget w m H η K) : 0 < η :=
  (div_pos h.pos (by positivity)).trans_le h.tail

theorem m_pos (h : TestBudget w m H η K) : 0 < m :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h.coord) h.pos.le

theorem cutoff_tail (hn : 1 ≤ n) (hk : cutoff n ≤ K) :
    Real.sqrt n / 2^K ≤ 1 / (n:ℝ)^99 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ≤ n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hp.le, by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^99)).trans
  rw [← pow_succ']
  exact cutoff_pow hn hk

theorem mass_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : TestBudget w m H η K) (hb : Coeff η B)
    {P : Row (2*n) →L[ℝ] F} {V : Numerics.Block (2*n) (2*r)}
    (hf : Forest η B P V) (hp : ‖P‖ ≤ H) (hv : Ortho V) (j : ℕ) :
    Frames.mass P (atOne B) V j ≤ 17*η :=
  weighted_mass_small hb hf hv.norm h.η_pos.le h.small
    ((div_le_div_of_nonneg_right hp (by positivity)).trans h.tail) j

/-- The reference and the perturbed smallness fields in Numerics.Dilation
can be checked without any norm bound on the normalized signal. -/
theorem dilation_small (h : TestBudget w m H η K) (hb : Coeff η B)
    {Z : Sq (2*n)} (hz : ‖Z - atOne B‖ ≤ 1/200) :
    ‖Z‖ ≤ 1/100 ∧ ‖atOne B‖ ≤ 1/100 := by
  have h₀ : ‖atOne B‖ ≤ 1/200 := (atOne_le B).trans
    ((hb.radius_le h.η_pos.le (by linarith only [h.small])).trans (by linarith only [h.small]))
  exact ⟨by linarith only [norm_le_norm_sub_add Z (atOne B), h₀, hz],
    by linarith only [h₀]⟩

end TestBudget

/-- Spectral identities, the choice of side of a true dilation frame,
and the three families of coefficient inequalities. There is no
hypothesis on powers evaluated at x = 1. -/
structure Side (b : Entry n ≃ Entry n) (w : Entry n → ℝ) (m η Δ : ℝ)
    (B : Fin K → Sq (2*n)) (W : Numerics.Block n r) (U : Numerics.Block n q) where
  d : Dilation n r q
  basis : d.extracted = U
  iso : Ortho U
  reference : d.B₀ = atOne B
  perturb : ‖d.B - atOne B‖ ≤ Δ
  combine : Numerics.Block r (2*r)
  source : d.side.comp d.W = W.comp combine
  ordinary : Forest η B d.side d.W
  weighted : ∀ i, Forest η B ((weight (fun t => w (b (i,t)))).comp d.side) d.W
  coordinate : ∀ i, Forest η B ((1/m : ℝ) • ((coord i).comp d.side)) d.W

namespace Side

/-- Construction of the interface used by the numerical response as
well as the comparison process. -/
def powers (s : Side b w m η Δ B W U) (ht : Isometry.Reference b T m W)
    (h : TestBudget w m H η K) (hb : Coeff η B) : Powers b w T r (17*η) m Δ U where
  d := s.d
  basis := s.basis
  iso := s.iso
  perturb := by rw [s.reference]; exact s.perturb
  tangent := by rw [s.source]; exact ht.approx_synth_mem s.combine
  incoherent := by rw [s.source]; exact ht.approx_incoherent s.combine
  ordinary := by
    rw [s.reference]
    exact h.mass_bound hb s.ordinary (s.d.restrict.trans h.one) s.d.true_iso
  weighted := by
    rw [s.reference]
    intro i
    exact h.mass_bound hb (s.weighted i)
      ((right_bound s.d.restrict _).trans (weight_bound h.pos.le (fun _ => h.weight _)))
      s.d.true_iso
  coordinate := by
    rw [s.reference]
    intro i j
    have hm := h.m_pos
    have hp : ‖(1/m : ℝ) • ((coord i).comp s.d.side)‖ ≤ H := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/m)
        ((opNorm_comp_le (coord i) s.d.side).trans
          (mul_le_one₀ (coord_norm i) (norm_nonneg _) s.d.restrict))).trans
      exact (div_le_iff₀ hm).mpr h.coord
    have hh := h.mass_bound hb (s.coordinate i) hp s.d.true_iso j
    rw [mass_smul _ _ _ _ (by positivity : (0:ℝ) ≤ 1/m), one_div, inv_mul_eq_div] at hh
    exact (div_le_iff₀ hm).mp hh

def approx (s : Side b w m η Δ B W U) (ht : Isometry.Reference b T m W)
    (h : TestBudget w m H η K) (hb : Coeff η B)
    (hs : (17*η + 5*H*Δ) * (1 + 4/100) ≤ ε) :
    Approx b w T r ε m U :=
  (s.powers ht h hb).approx h.one h.weight h.coord hs

end Side

end Fast.Comparison
