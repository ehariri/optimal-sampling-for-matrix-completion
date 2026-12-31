import Fast.CoeffShapes
import Fast.MaskAverage
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Minkowski on the original mask and coefficient moment bounds

The weighted real vector indexed by all masks implements the Bernoulli
moment norm exactly, including at p = 0 and p = 1. Integration concerns
the deterministic parameters of a filter expansion only. The same
mask is used in every summand, every integral, and every factor.
-/

open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace Fast.Coefficients
open MaskAverage

section Lp

variable {I J : Type*} [Fintype I] {p : ℝ} {m : ℕ}

def moment (p : ℝ) (m : ℕ) (f : Finset I → ℝ) :=
  bernoulli p (fun Ω => |f Ω| ^ m)

def lp (p : ℝ) (m : ℕ) (f : Finset I → ℝ) :=
  moment p m f ^ (1/(m:ℝ) : ℝ)

theorem moment_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset I → ℝ) :
    0 ≤ moment p m f :=
  sum_nonneg fun Ω _ => mul_nonneg (weight_nonneg hp hp' Ω) (pow_nonneg (abs_nonneg _) _)

theorem lp_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset I → ℝ) :
    0 ≤ lp p m f :=
  Real.rpow_nonneg (moment_nonneg hp hp' f) _

theorem lp_pow (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < m) (f : Finset I → ℝ) :
    lp p m f ^ m = moment p m f := by
  rw [lp, one_div, Real.rpow_inv_natCast_pow (moment_nonneg hp hp' f) hm.ne']

theorem lp_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) {f g : Finset I → ℝ}
    (h : ∀ Ω, |f Ω| ≤ |g Ω|) : lp p m f ≤ lp p m g :=
  Real.rpow_le_rpow (moment_nonneg hp hp' f)
    (bernoulli_mono hp hp' fun Ω => pow_le_pow_left₀ (abs_nonneg _) (h Ω) _) (by positivity)

theorem lp_mul (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < m) (a : ℝ) (f : Finset I → ℝ) :
    lp p m (fun Ω => a * f Ω) = |a| * lp p m f := by
  have h : moment p m (fun Ω => a * f Ω) = |a|^m * moment p m f := by
    simp only [moment, bernoulli, abs_mul, mul_pow, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [lp, lp, h, one_div, Real.mul_rpow (by positivity) (moment_nonneg hp hp' f),
    Real.pow_rpow_inv_natCast (abs_nonneg _) hm.ne']

private def embed (p : ℝ) (m : ℕ) (f : Finset I → ℝ) :
    PiLp (m:ℝ≥0∞) (fun _ : Finset I => ℝ) :=
  WithLp.toLp _ fun Ω => (weight p Ω)^((m:ℝ)⁻¹) * f Ω

private theorem norm_embed [Fact (1 ≤ (m:ℝ≥0∞))] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 0 < m) (f : Finset I → ℝ) :
    ‖embed p m f‖ = lp p m f := by
  rw [PiLp.norm_eq_of_nat m rfl, lp, moment, bernoulli]
  refine congrArg (fun z : ℝ => z ^ (1/(m:ℝ) : ℝ)) (sum_congr rfl ?_)
  intro Ω _
  change ‖weight p Ω ^ ((m:ℝ)⁻¹) * f Ω‖ ^ m = _
  have hw := weight_nonneg hp hp' Ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _), mul_pow,
    Real.rpow_inv_natCast_pow hw hm.ne']

theorem lp_sum (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < m)
    (s : Finset J) (f : J → Finset I → ℝ) :
    lp p m (fun Ω => ∑ j ∈ s, f j Ω) ≤ ∑ j ∈ s, lp p m (f j) := by
  letI : Fact (1 ≤ (m:ℝ≥0∞)) := ⟨by exact_mod_cast hm⟩
  have h : embed p m (fun Ω => ∑ j ∈ s, f j Ω) = ∑ j ∈ s, embed p m (f j) := by
    ext Ω
    rw [← PiLp.proj_apply (𝕜 := ℝ) (m:ℝ≥0∞) (fun _ : Finset I => ℝ) Ω (∑ j ∈ s, embed p m (f j)), map_sum]
    simp [embed, mul_sum]
  simp_rw [← norm_embed hp hp' hm]
  rw [h]
  exact norm_sum_le _ _

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- Integral Minkowski for the Bernoulli law, with an arbitrary external measure. -/
theorem lp_integral (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < m)
    {f : A → Finset I → ℝ} (hf : ∀ Ω, Integrable (fun a => f a Ω) μ) :
    Integrable (fun a => lp p m (f a)) μ ∧
    lp p m (fun Ω => ∫ a, f a Ω ∂μ) ≤ ∫ a, lp p m (f a) ∂μ := by
  letI : Fact (1 ≤ (m:ℝ≥0∞)) := ⟨by exact_mod_cast hm⟩
  have hi : Integrable (fun a => embed p m (f a)) μ := by
    apply Integrable.of_eval_piLp
    intro Ω
    exact (hf Ω).const_mul _
  have he : embed p m (fun Ω => ∫ a, f a Ω ∂μ) = ∫ a, embed p m (f a) ∂μ := by
    ext Ω
    rw [eval_integral_piLp hi.eval_piLp]
    simp only [embed, PiLp.toLp_apply, integral_const_mul]
  simp_rw [← norm_embed hp hp' hm]
  rw [he]
  exact ⟨hi.norm, norm_integral_le_integral_norm _⟩

/-- A normalized integral of terms costs no additional factor. We allow
subprobability weights relative to any external measure. -/
theorem lp_mixture (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < m)
    {f : A → Finset I → ℝ} {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hi : Integrable w μ) (ht : (∫ a, w a ∂μ) ≤ 1)
    (hf : ∀ Ω, Integrable (fun a => w a * f a Ω) μ)
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ a, lp p m (f a) ≤ R) :
    lp p m (fun Ω => ∫ a, w a * f a Ω ∂μ) ≤ R := by
  obtain ⟨h₁,h₂⟩ := lp_integral hp hp' hm (f := fun a Ω => w a * f a Ω) hf
  apply h₂.trans
  apply (integral_mono h₁ (hi.mul_const R) ?_).trans
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left hr ht
  · intro a
    simp only [lp_mul hp hp' hm, abs_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (h a) (hw a)

end Lp

/-- Filter and trace constants. The sampling scale is θ. -/
structure Rates (p α C B θ : ℝ) : Prop where
  p_nonneg : 0 ≤ p
  p_le : p ≤ 1
  alpha_nonneg : 0 ≤ α
  alpha_le : α ≤ 1/80
  C_ge : 1 ≤ C
  B_ge : 1 ≤ B
  theta_nonneg : 0 ≤ θ
  theta_le : θ ≤ 1

variable {I : Type*} [Fintype I] {p α C B θ : ℝ} {n k t d : ℕ}

/-- A normalized expansion of one shape. For an atom the only probability
hypothesis is on the unweighted even moment with the matching factor.
The integral constructor allows the choices of local connector weights
and active slots to vary, as long as they stay within one shape. -/
inductive Term (p α C B θ : ℝ) (n k t : ℕ) (u : Shape) :
    (Finset I → ℝ) → Prop where
  | atom {g : Finset I → ℝ} {G : TraceGraph.Graph} {c : Fin u.degree → ℝ}
      (hG : TraceSize u k t G)
      (hc : ∀ i, |c i| ≤ C^(u.q i + 1) * ((u.q i).factorial : ℝ)^α)
      (hraw : moment p (2*k) g * (Gain.gain G.Q : ℝ) ≤ (2*n:ℝ) * (B*θ)^G.s) :
      Term p α C B θ n k t u (fun Ω => (∏ i, c i) * g Ω)
  | aggregated {g : Finset I → ℝ} {Q : ℕ} {c : Fin u.degree → ℝ}
      (hraw : moment p (2*k) g * (Gain.gain Q : ℝ) ≤ (2*n:ℝ) * (B*θ)^(2*k*u.degree))
      (hmatch : k * Gain.heavy u.q ≤ 2*Q)
      (hc : ∀ i, |c i| ≤ C^(u.q i + 1) * ((u.q i).factorial : ℝ)^α)
      (ht : t = 1) :
      Term p α C B θ n k t u (fun Ω => (∏ i, c i) * g Ω)
  | dominated {f g : Finset I → ℝ}
      (hg : Term p α C B θ n k t u g)
      (hle : ∀ Ω, |f Ω| ≤ |g Ω|) :
      Term p α C B θ n k t u f
  | zero : Term p α C B θ n k t u (fun _ => 0)
  | blend {f g : Finset I → ℝ} {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (hf : Term p α C B θ n k t u f) (hg : Term p α C B θ n k t u g) :
      Term p α C B θ n k t u (fun Ω => a * f Ω + b * g Ω)
  | limit {f : ℕ → Finset I → ℝ} {g : Finset I → ℝ}
      (hf : ∀ i, Term p α C B θ n k t u (f i))
      (hl : Filter.Tendsto f Filter.atTop (nhds g)) :
      Term p α C B θ n k t u g
  | integral {A : Type} [MeasurableSpace A] {μ : Measure A} {w : A → ℝ}
      {f : A → Finset I → ℝ}
      (hw : ∀ a, 0 ≤ w a) (hi : Integrable w μ) (ht : (∫ a, w a ∂μ) ≤ 1)
      (hf : ∀ Ω, Integrable (fun a => w a * f a Ω) μ)
      (hterm : ∀ a, Term p α C B θ n k t u (f a)) :
      Term p α C B θ n k t u (fun Ω => ∫ a, w a * f a Ω ∂μ)

/-- A forest moment after summing over center decorations. No single
graph need witness all terms of the sum. -/
theorem Term.raw {u : Shape} {g : Finset I → ℝ} {Q : ℕ} {c : Fin u.degree → ℝ}
    (hraw : moment p (2*k) g * (Gain.gain Q : ℝ) ≤ (2*n:ℝ) * (B*θ)^(2*k*u.degree))
    (hmatch : k * Gain.heavy u.q ≤ 2*Q)
    (hc : ∀ i, |c i| ≤ C^(u.q i + 1) * ((u.q i).factorial : ℝ)^α) :
    Term p α C B θ n k 1 u (fun Ω => (∏ i, c i) * g Ω) :=
  .aggregated hraw hmatch hc rfl

theorem Term.bound {u : Shape} {f : Finset I → ℝ}
    (h : Term p α C B θ n k t u f) (hr : Rates p α C B θ) (hk : 0 < k) :
    lp p (2*k) f ≤ (2*n:ℝ)^(1/(2*(k:ℝ)) : ℝ) * (4*C^2*B^2*θ)^u.degree / Gain.root t := by
  have hm : 0 < 2*k := by omega
  induction h with
  | @atom g G c hG hc hraw =>
    have hlo := hG.lower
    have hup := hG.upper
    rw [← Fintype.card_fin u.degree] at hlo hup
    have h := Gain.coefficient u.q c hr.alpha_nonneg hr.alpha_le hk u.sum_q_le
      hG.matching hG.extra hr.C_ge hc hr.B_ge hr.theta_nonneg hr.theta_le hlo hup
      (moment_nonneg hr.p_nonneg hr.p_le g) (by positivity) hraw
    rw [lp_mul hr.p_nonneg hr.p_le hm, lp, Nat.cast_mul, Nat.cast_ofNat]
    rw [Fintype.card_fin] at h
    exact h
  | @aggregated g Q c hraw hmatch hc ht =>
    have hlo : 2*k*Fintype.card (Fin u.degree) ≤ 2*k*u.degree := by simp
    have hup : 2*k*u.degree ≤ 2*(2*k*Fintype.card (Fin u.degree)) := by
      rw [Fintype.card_fin]; omega
    have h := Gain.coefficient u.q c hr.alpha_nonneg hr.alpha_le hk u.sum_q_le
      hmatch (Or.inl ht) hr.C_ge hc hr.B_ge hr.theta_nonneg hr.theta_le hlo hup
      (moment_nonneg hr.p_nonneg hr.p_le g) (by positivity) hraw
    rw [lp_mul hr.p_nonneg hr.p_le hm, lp, Nat.cast_mul, Nat.cast_ofNat]
    rw [Fintype.card_fin] at h
    exact h
  | dominated _ hle ih =>
    exact (lp_mono hr.p_nonneg hr.p_le _ hle).trans ih
  | zero =>
    have := hr.theta_nonneg
    have hm' : 0 < 1 / ((↑(2*k) : ℝ)) := by positivity
    simp only [lp,moment,bernoulli,abs_zero,zero_pow hm.ne',mul_zero,sum_const_zero,
      Real.zero_rpow hm'.ne']
    unfold Gain.root
    positivity
  | @blend f g a b ha hb hab _ _ ih ih' =>
    have l := lp_sum hr.p_nonneg hr.p_le hm univ (fun i : Bool =>
      if i then fun Ω => a * f Ω else fun Ω => b * g Ω)
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at l
    rw [lp_mul hr.p_nonneg hr.p_le hm,lp_mul hr.p_nonneg hr.p_le hm,
      abs_of_nonneg ha,abs_of_nonneg hb] at l
    refine l.trans ((add_le_add (mul_le_mul_of_nonneg_left ih ha)
      (mul_le_mul_of_nonneg_left ih' hb)).trans_eq ?_)
    rw [← add_mul,hab,one_mul]
  | @limit f g _ hl ih =>
    have hcont : Continuous (lp (I := I) p (2*k)) := by
      unfold lp moment bernoulli
      exact (continuous_finset_sum _ (fun Ω _ =>
        continuous_const.mul ((continuous_apply Ω).abs.pow _))).rpow_const
          (fun _ => .inr (by positivity))
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hl) (Filter.Eventually.of_forall ih)
  | integral hw hi ht hf _ ih =>
    have := hr.theta_nonneg
    exact lp_mixture hr.p_nonneg hr.p_le hm hw hi ht hf (by unfold Gain.root; positivity) ih

/-- Grouping by distinct plane shapes. Terms may be integrals, so different
decorations of one shape do not count separately. -/
def Expansion (p α C B θ : ℝ) (n k t d : ℕ) (Y : Finset I → ℝ) : Prop :=
  ∃ (s : Finset Shape) (f : Shape → Finset I → ℝ),
    (∀ u ∈ s, u.degree = d) ∧
    (∀ u ∈ s, Term p α C B θ n k t u (f u)) ∧
    ∀ Ω, |Y Ω| ≤ ∑ u ∈ s, |f u Ω|

theorem Expansion.bound {Y : Finset I → ℝ} (h : Expansion p α C B θ n k t d Y)
    (hr : Rates p α C B θ) (hk : 0 < k) :
    lp p (2*k) Y ≤ (2*n:ℝ)^(1/(2*(k:ℝ)) : ℝ) * (16*C^2*B^2*θ)^d / Gain.root t := by
  obtain ⟨s,f,hd,hf,hY⟩ := h
  let R := (2*n:ℝ)^(1/(2*(k:ℝ)) : ℝ) * (4*C^2*B^2*θ)^d / Gain.root t
  have hR : 0 ≤ R := by
    have := hr.theta_nonneg
    unfold R Gain.root
    positivity
  have hcard : (s.card:ℝ) ≤ 4^d := by exact_mod_cast Shape.card_le s hd
  calc
    _ ≤ lp p (2*k) (fun Ω => ∑ u ∈ s, |f u Ω|) :=
      lp_mono hr.p_nonneg hr.p_le _ fun Ω => (hY Ω).trans (le_abs_self _)
    _ ≤ ∑ u ∈ s, lp p (2*k) (fun Ω => |f u Ω|) :=
      lp_sum hr.p_nonneg hr.p_le (by omega) s (fun u Ω => |f u Ω|)
    _ ≤ ∑ _ ∈ s, R := by
      apply sum_le_sum
      intro u hu
      have hu' := (hf u hu).bound hr hk
      rw [hd u hu] at hu'
      exact (lp_mono hr.p_nonneg hr.p_le _ (g := f u) (fun Ω => (abs_abs _).le)).trans hu'
    _ ≤ (4:ℝ)^d * R := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hR
    _ = _ := by
      rw [show (16:ℝ)*C^2*B^2*θ = 4*(4*C^2*B^2*θ) by ring, mul_pow 4]
      unfold R
      ring

end Fast.Coefficients
