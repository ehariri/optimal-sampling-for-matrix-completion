import Fast.ConstantsRate
import Fast.NumericsImplementation

/-!
# Joint regime for comparison, initialization, and implementation

We derive the scalar inputs of the recovery theorem from one sampling
inequality. The dimension and rank restrictions required by intermediate
estimates follow from that inequality and p ≤ 1. The rate is uniform in
the positive singular values and the number of comparison stages.
-/

open Fast.Comparison Fast.Comparison.Spectral Fast.Comparison.Canonical Fast.Isometry
open scoped Classical
noncomputable section
namespace Fast.Constants

/-- All deterministic inequalities at the chosen moment cutoff. -/
structure Setup (n r : ℕ) (μ p C η δ θ : ℝ) : Prop where
  dimension : 4096 ≤ n
  rank_pos : 1 ≤ r
  rank_le : r ≤ n
  incoherence : 1 ≤ μ
  C_ge : 2 ≤ C
  C_le : C ≤ n
  p_pos : 0 < p
  p_le : p ≤ 1
  p_inv : 1/p ≤ n
  leverage : μ*r/n ≤ 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1/4
  η_pos : 0 < η
  θ_pos : 0 < θ
  rip : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p
  positive : 0 < cutoff n
  degree : cutoff n ≤ n
  doubling : n ≤ 2^(cutoff n)
  rates : Coefficients.Rates p Gevrey.alpha C Raw.B θ
  small : 32 * (cutoff n:ℝ) * ((μ*r/n)/p) ≤ θ^2
  tail : 32*C^2*Raw.B^2*θ ≤ η
  series : Small η C Gevrey.alpha
  floor : 1/(n:ℝ)^17 ≤ η
  differential : 2*kernelConstant ≤ n
  contraction : 2*kernelConstant * (δ + 30 * (25*η)) ≤ 1/8
  core : Numerics.coreLip ≤ n
  filter : kernelConstant * Real.sqrt n ≤ (n:ℝ)^2

variable {n r : ℕ} {C μ p η δ θ : ℝ}

theorem setup (hC : 2 ≤ C) (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (hp : p ≤ 1)
    (hs : sample C * μ * r * Real.log n / n ≤ p) :
    Setup n r μ p C (eta C) delta (theta C) := by
  obtain ⟨hsize,hlev⟩ := sparse_size hn hr hμ hp hs
  unfold threshold at hsize
  simp only [max_le_iff] at hsize
  obtain ⟨hn₀,hc,hk,hcore,he⟩ := hsize
  have hn' : 4096 ≤ n := by exact_mod_cast hn₀
  have hn₁ : (1:ℝ) ≤ n := by linarith only [hn₀]
  have hr' : (r:ℝ) ≤ n := (le_mul_of_one_le_left (by positivity) hμ).trans hlev
  have hrip := rip_rate hn hμ hs
  have hpn := inverse_rate hn hr hμ delta_pos (by linarith only [delta_le]) hrip
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hpn) (by positivity)
  have he' := eta_pos hC
  have hk' : kernelConstant ≤ n := by linarith only [hk, kernel_pos]
  refine ⟨hn',hr,by exact_mod_cast hr',hμ,hC,hc,hp',hp,
    (div_le_iff₀ hp').mpr (by rwa [mul_comm]), (div_le_one (by positivity)).mpr hlev,
    delta_pos,by linarith only [delta_le],he',theta_pos hC,hrip,cutoff_pos hn,
    Windows.cutoff_le_dim hn',?_,?_,raw_rate hC hn hμ hp' hs,
    tail hC,series hC,?_,hk,contraction C,hcore,?_⟩
  · have hpow : (n:ℝ) ≤ 2^(cutoff n) := by
      calc
        _ = (n:ℝ)^1 := (pow_one _).symm
        _ ≤ (n:ℝ)^100 := pow_le_pow_right₀ hn₁ (by decide)
        _ ≤ _ := cutoff_pow (by omega) le_rfl
    exact_mod_cast hpow
  · exact ⟨hp'.le,hp,Gevrey.alpha_pos.le,by norm_num [Gevrey.alpha],
      by linarith only [hC],Raw.B_one,(theta_pos hC).le,theta_le hC⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he',mul_comm] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ (n:ℝ)^17 by
        simpa using pow_le_pow_right₀ hn₁ (show 1 ≤ 17 by decide)) he'.le)
  · rw [sq]
    exact mul_le_mul hk' (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hn₁]⟩)
      (Real.sqrt_nonneg _) (by positivity)

/-- The constants are chosen before the dimension, rank, incoherence
and sampling fraction. There is no further large-n hypothesis. -/
theorem exists_constants (hC : 2 ≤ C) :
    ∃ D η δ θ : ℝ, 0 < D ∧ 0 < η ∧ 0 < δ ∧ 0 < θ ∧
      ∀ (n r : ℕ) (μ p : ℝ), 2 ≤ n → 1 ≤ r → 1 ≤ μ → p ≤ 1 →
        D * μ * r * Real.log n / n ≤ p → Setup n r μ p C η δ θ :=
  ⟨sample C, eta C, delta, theta C, sample_pos C, eta_pos hC, delta_pos, theta_pos hC,
    fun _ _ _ _ => setup hC⟩

/-- The finite product measure used by the isometry proof is the same
one as for the coefficient traces and their downstream failure events. -/
theorem probability_eq (p : ℝ) (bad : MatrixCompletion.Sample n n → Prop) :
    MaskAverage.probability p bad = MatrixCompletion.eventProbability p bad := by
  simp only [MaskAverage.probability, MaskAverage.bernoulli, MatrixCompletion.eventProbability]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  by_cases h : bad Ω
  · simp [h,MaskAverage.weight,MatrixCompletion.bernoulliWeight,MatrixCompletion.Entry]
  · simp [h]

namespace Setup

variable {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}

theorem leverage_pos (h : Setup n r μ p C η δ θ) : 0 < μ*r/n := by
  have := h.incoherence
  have := h.rank_pos
  have := h.dimension
  positivity

theorem rates_ge (h : Setup n r μ p C η δ θ) : 1 ≤ C := by linarith only [h.C_ge]

theorem geometry_failure [NeZero n] (h : Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) :
    MaskAverage.probability p (fun Ω => ¬ Geometry S μ p δ Ω) ≤ 1/(n:ℝ)^20 := by
  have hn := h.dimension
  rw [probability_eq]
  apply (Isometry.geometry_failure S (by omega) h.rank_pos h.incoherence inc
    h.p_le h.δ_pos h.δ_le h.rip).trans
  rw [inv_pow,← one_div]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn' (by decide))

theorem coefficient_failure (h : Setup n r μ p C η δ θ) {X : Coefficients.Family n (cutoff n)}
    (inp : Coefficients.Inputs S μ p Gevrey.alpha C Raw.B θ X) :
    MaskAverage.probability p (fun Ω => ¬ Coefficients.Listed S μ p η X Ω) ≤ 1/(n:ℝ)^20 :=
  inp.listed h.rates (by have := h.dimension; omega) h.rank_le le_rfl h.degree h.η_pos h.tail

theorem regime (h : Setup n r μ p C η δ θ) (i : Input n)
    (hμ : i.μ = μ) (hη : i.η = η) (hδ : i.δ = δ) :
    Input.Regime i (cutoff n) C Gevrey.alpha := by
  have := h.dimension
  refine ⟨by omega,by rw [hμ]; exact h.incoherence,le_rfl,h.positive,
    by rw [hη]; exact h.series,h.C_le,by rw [hη]; exact h.floor,h.differential,?_⟩
  rw [hη,hδ]
  exact h.contraction

theorem parameters [NeZero n] (h : Setup n r μ p C η δ θ) (i : Input n)
    (hμ : i.μ = μ) (hη : i.η = η) (hδ : i.δ = δ) (Q : Jets n) :
    Parameters (i.run Q (cutoff n)) i.S i.μ i.η C Gevrey.alpha (cutoff n) :=
  (h.regime i hμ hη hδ).parameters Q

theorem budget [NeZero n] (h : Setup n r μ p C η δ θ) (i : Input n)
    (hμ : i.μ = μ) (hη : i.η = η) (hδ : i.δ = δ) (Q : Jets n)
    (g : Geometry i.S i.μ i.p i.δ i.Ω) :
    Numerics.Budget (i.run Q (cutoff n)) i.η :=
  Numerics.Budget.of_parameters (h.parameters i hμ hη hδ Q) g (h.regime i hμ hη hδ).floor le_rfl

end Setup
end Fast.Constants
