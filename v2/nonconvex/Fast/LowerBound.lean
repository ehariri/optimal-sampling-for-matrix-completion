import Fast.LowerProbRate
import Fast.LowerProbLimit
import Fast.LowerFrame

/-!
# A matching rectangular lower bound for exact matrix completion

The budget is one 128th of the minimum of the number of entries and
μrN log(2N). N is the longer dimension. Both the Bernoulli expected
budget and the uniform fixed-size budget give the same explicit bound.
The decoder may be randomized. We bound success on a fixed target
chosen before either source of randomness. The target has exact rank r
and all positive singular values equal to one.
-/

open Finset MatrixCompletion MatrixCompletion.Minimax MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Fast.LowerBound

variable {n m r k : ℕ} {μ p : ℝ}

/-- The budget and the average success use the same law. -/
inductive Design (n m : ℕ)
  | bernoulli (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
  | fixed (k : ℕ) (hk : k ≤ n*m)

def Design.law : Design n m → Law (Entry n m)
  | .bernoulli _ hp hp' => Law.bern _ hp hp'
  | .fixed _ hk => Law.uniform _ (hk.trans_eq (population n m).symm)

def Design.spend : Design n m → ℝ
  | .bernoulli p _ _ => p * ((n:ℝ)*m)
  | .fixed k _ => k

theorem Design.spend_nonneg (d : Design n m) : 0 ≤ d.spend := by
  cases d <;> unfold spend <;> positivity

theorem Design.negative (d : Design n m) : d.law.Negative := by
  cases d with
  | bernoulli p hp hp' => exact Law.negative_bern hp hp'
  | fixed k hk => exact Law.negative_uniform (hk.trans_eq (population n m).symm)

theorem Design.lower (d : Design n m) (hn : 0 < n) (hm : 0 < m)
    (hb : d.spend ≤ budget n m r μ) : d.law.Lower d.spend := by
  have hN : 0 < Fintype.card (Entry n m) := by rw [population]; positivity
  have h := hb.trans (budget_small n m r μ)
  cases d with
  | bernoulli p hp hp' =>
    change p * ((n:ℝ)*m) ≤ _ at h
    have hs : p ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)*m)
      linarith only [h,show 0 < (n:ℝ)*m by positivity]
    have hl := Law.lower_bern hN hp hp' hs
    rw [population,Nat.cast_mul] at hl
    exact hl
  | fixed k hk =>
    change (k:ℝ) ≤ _ at h
    have hk' : 2*k ≤ Fintype.card (Entry n m) := by
      rw [population]
      have : 2*(k:ℝ) ≤ n*(m:ℝ) := by linarith only [h,show 0 < (n:ℝ)*m by positivity]
      exact_mod_cast this
    exact Law.lower_uniform hN hk'

theorem rank_eq {X : Mat n m} (S : CompactSVD X r) (h : ∀ i, S.σ i = 1) :
    X.rank = r := by
  have e : X = S.U * S.V.transpose := by
    have he := S.reconstruct
    rw [show S.σ = fun _ => 1 by funext i; exact h i, Matrix.diagonal_one, Matrix.mul_one] at he
    exact he
  have hI : (S.U.transpose * X) * S.V = 1 := by
    apply (congrArg (fun Z => S.U.transpose * Z * S.V) e).trans
    rw [← Matrix.mul_assoc S.U.transpose, S.orthU, Matrix.one_mul, S.orthV]
  apply le_antisymm
  · rw [e]
    exact (Matrix.rank_mul_le_left ..).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))
  · have hle := (Matrix.rank_mul_le_left (S.U.transpose * X) S.V).trans
      (Matrix.rank_mul_le_right S.U.transpose X)
    rwa [hI,Matrix.rank_one,Fintype.card_fin] at hle

/-- The hard subclass consists entirely of condition-number-one targets. -/
def Target (r : ℕ) (μ : ℝ) (X : Mat n m) : Prop :=
  X.rank = r ∧ ∃ S : CompactSVD X r, Incoherent S μ ∧ ∀ i, S.σ i = 1

/-- A single hard target for an arbitrary randomized decoder. Its choice
may depend on the decoder but is independent of the observed mask. -/
theorem lower_bound (d : Design n m) (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (hb : d.spend ≤ budget n m r μ) (A : Decoder n m) :
    ∃ X : Mat n m, Target r μ X ∧ d.law.avg (success A X) ≤ bound (max n m) := by
  obtain ⟨F⟩ := rectangular_family hr hrn hrm hμ
  have hmean := mean_lower F hn hr hrn hrm hμ
    (d.lower (by omega) (by omega) hb) d.spend_nonneg hb
  have hp : 0 < ((2:ℝ)*(max n m:ℕ))^(7/8:ℝ) / 8 := by
    have : 0 < max n m := by omega
    positivity
  obtain ⟨b,hs⟩ := fixed_adversary F.toPairedInputs d.law A
  obtain ⟨S,hinc,hσ⟩ := F.admissible b
  refine ⟨F.matrix b,⟨rank_eq S hσ,S,hinc,hσ⟩,?_⟩
  apply hs.trans
  apply (Law.survival d.negative F.disj (hp.trans_le hmean)).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) hp hmean).trans_eq
  unfold bound
  ring

theorem bernoulli_lower (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : p * ((n:ℝ)*m) ≤ budget n m r μ)
    (A : Decoder n m) :
    ∃ X : Mat n m, Target r μ X ∧
      MaskAverage.bernoulli p (success A X) ≤ bound (max n m) :=
  lower_bound (.bernoulli p hp hp') hn hr hrn hrm hμ hb A

theorem uniform_lower (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (hk : k ≤ n*m) (hb : (k:ℝ) ≤ budget n m r μ) (A : Decoder n m) :
    ∃ X : Mat n m, Target r μ X ∧
      MaskAverage.fixed k (success A X) ≤ bound (max n m) := by
  obtain ⟨X,hX,h⟩ := lower_bound (.fixed k hk) hn hr hrn hrm hμ hb A
  rw [Design.law,Law.avg_uniform] at h
  exact ⟨X,hX,h⟩

/-- Exact convergence of an infinite randomized trajectory has the same
obstruction. The trajectory is allowed to depend on the entire observation
record and to have arbitrary dependence between its iterates. -/
theorem convergence_lower (d : Design n m) (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (hb : d.spend ≤ budget n m r μ) (A : Procedure n m) :
    ∃ X : Mat n m, Target r μ X ∧ d.law.avg (pathSuccess A X) ≤ bound (max n m) := by
  obtain ⟨X,hX,h⟩ := lower_bound d hn hr hrn hrm hμ hb (asDecoder A)
  exact ⟨X,hX,(sum_le_sum fun Ω _ =>
    mul_le_mul_of_nonneg_left (path_le A X Ω) (d.law.nonneg Ω)).trans h⟩

/-- Worst-case success optimized over all randomized estimators. -/
def minimax (d : Design n m) (r : ℕ) (μ : ℝ) :=
  ⨆ A : Decoder n m, ⨅ X : {X : Mat n m // Target r μ X}, d.law.avg (success A X.val)

theorem success_nonneg (d : Design n m) (A : Decoder n m) (X : Mat n m) :
    0 ≤ d.law.avg (success A X) :=
  sum_nonneg fun Ω _ => mul_nonneg (d.law.nonneg Ω) measureReal_nonneg

theorem minimax_nonneg (d : Design n m) (r : ℕ) (μ : ℝ) : 0 ≤ minimax d r μ :=
  Real.iSup_nonneg fun A => Real.iInf_nonneg fun X => success_nonneg d A X.val

theorem minimax_bound (d : Design n m) (hn : 16 ≤ max n m)
    (hr : 1 ≤ r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (hb : d.spend ≤ budget n m r μ) :
    minimax d r μ ≤ bound (max n m) := by
  refine Real.iSup_le (fun A => ?_) (by unfold bound; positivity)
  obtain ⟨X,hX,h⟩ := lower_bound d hn hr hrn hrm hμ hb A
  refine (ciInf_le ?_ (⟨X,hX⟩ : {X : Mat n m // Target r μ X})).trans h
  refine ⟨0,?_⟩
  rintro _ ⟨Y,rfl⟩
  exact success_nonneg d A Y.val

/-- All parameters may vary. Only the long dimension must tend to infinity,
so this covers growing rank, rectangular matrices and either law at each size. -/
theorem minimax_tendsto {J : Type*} {l : Filter J}
    {n m r : J → ℕ} {μ : J → ℝ} (d : ∀ i, Design (n i) (m i))
    (hN : Tendsto (fun i => max (n i) (m i)) l atTop)
    (hs : ∀ᶠ i in l, 1 ≤ r i ∧ r i ≤ n i ∧ r i ≤ m i ∧ 1 ≤ μ i ∧
      (d i).spend ≤ budget (n i) (m i) (r i) (μ i)) :
    Tendsto (fun i => minimax (d i) (r i) (μ i)) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => minimax_nonneg ..) ?_
    (bound_tendsto.comp hN)
  filter_upwards [hs,hN.eventually (eventually_ge_atTop 16)] with i hi hn
  exact minimax_bound (d i) hn hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2

end Fast.LowerBound
