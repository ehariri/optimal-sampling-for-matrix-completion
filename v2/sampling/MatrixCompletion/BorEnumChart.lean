import MatrixCompletion.BorEnumLists

/-! # Regular solutions of polynomial chart equations

Observation values enter the right-hand side of the system. Keeping all
regular solutions is harmless, including extra solutions that fail other
chart conditions. Only coverage of the true target is needed.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Minimax Leverage Module SampleReuse
attribute [local instance] rectMatSpace rectMatSingleton
  UniqueObservation.matBorel UniqueObservation.matLC UniqueObservation.matSC

/-- One chart for one mask. Constants in the equations can include the
prescribed leverage scores. -/
structure BorPolynomialChart (n m : ℕ) (ι κ : Type) where
  value : (ι → ℝ) → Mat n m
  value_cont : Continuous value
  system : (ι → ℝ) → κ → ℝ
  cubic : ∀ j, ∃ p : MvPolynomial ι ℝ, p.totalDegree < 4 ∧
    ∀ z, system z j = MvPolynomial.eval z p
  data : Mat n m → κ → ℝ
  data_cont : Continuous data

variable {n m r D : ℕ} {α ι κ : Type} [Fintype ι] [Fintype κ]

namespace BorPolynomialChart

/-- The observation, output relation on solutions of full column rank. -/
def pairs (A : BorPolynomialChart n m ι κ) : Set (Mat n m × Mat n m) :=
  {p | ∃ z, A.value z = p.2 ∧ A.system z = A.data p.1 ∧
    Function.Injective (fderiv ℝ A.system z)}

private theorem smooth_eval (p : MvPolynomial ι ℝ) :
    ContDiff ℝ 1 (fun z => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (contDiff_const (c:=a) : ContDiff ℝ 1 (fun _ : ι → ℝ => a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

theorem smooth (A : BorPolynomialChart n m ι κ) : ContDiff ℝ 1 A.system := by
  apply contDiff_pi.mpr
  intro j
  obtain ⟨p,_,hp⟩ := A.cubic j
  simp_rw [hp]
  exact smooth_eval p

open private UniqueObservation.sigma_inter UniqueObservation.sigma_open
  UniqueObservation.sigma_closed from MatrixCompletion.BorUnique in
/-- The equations give a closed set and derivative injectivity is open.
Continuous projection of their intersection preserves σ-compactness. -/
theorem sigma (A : BorPolynomialChart n m ι κ) : IsSigmaCompact A.pairs := by
  let space := Mat n m × (ι → ℝ)
  let eqs : Set space := {p | A.system p.2 = A.data p.1}
  let reg : Set space := {p | Function.Injective (fderiv ℝ A.system p.2)}
  let out : space → Mat n m × Mat n m := fun p => (p.1, A.value p.2)
  have closed : IsClosed eqs :=
    isClosed_eq (A.smooth.continuous.comp continuous_snd) (A.data_cont.comp continuous_fst)
  have op : IsOpen reg := ContinuousLinearMap.isOpen_injective.preimage
    ((A.smooth.continuous_fderiv le_rfl).comp continuous_snd)
  have cont : Continuous out := continuous_fst.prodMk (A.value_cont.comp continuous_snd)
  have eq : A.pairs = out '' (eqs ∩ reg) := by
    ext p
    rcases p with ⟨y,x⟩
    constructor
    · rintro ⟨z,hx,he,hi⟩
      exact ⟨(y,z),⟨he,hi⟩,Prod.ext rfl hx⟩
    · rintro ⟨⟨a,z⟩,⟨he,hi⟩,e⟩
      have ay : a = y := congrArg Prod.fst e
      subst a
      exact ⟨z,congrArg Prod.snd e,he,hi⟩
  rw [eq]
  exact (UniqueObservation.sigma_inter (UniqueObservation.sigma_closed closed)
    (UniqueObservation.sigma_open op)).image cont

omit [Fintype ι] [Fintype κ] in
/-- Subtracting the data does not increase the degree bound. -/
theorem shifted (A : BorPolynomialChart n m ι κ) (Y : Mat n m) (j : κ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree < 4 ∧
      ∀ z, (A.system z - A.data Y) j = MvPolynomial.eval z p := by
  obtain ⟨p,hp,eq⟩ := A.cubic j
  refine ⟨p - MvPolynomial.C (A.data Y j), ?_, fun z => ?_⟩
  · exact (MvPolynomial.totalDegree_sub _ _).trans_lt
      (max_lt hp (by rw [MvPolynomial.totalDegree_C]; decide))
  · simp [eq]

end BorPolynomialChart

/-- Geometric chart premise. There is no enumeration, list cardinality,
or measurability requirement on the set of solutions. The finite index
types bound only the number of charts and scalar variables. -/
def BorCharts (n m r D : ℕ) : Prop :=
  ∀ z : Scores n m, Realized r z →
    ∃ (α ι κ : Type) (_ : Fintype α) (_ : Fintype ι) (_ : Fintype κ),
      Fintype.card α ≤ (r+1)^(2*(n+m)) ∧ Fintype.card ι ≤ 5*r*n ∧
      ∃ F : Sample n m → α → BorPolynomialChart n m ι κ,
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          ∃ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S ∧ finrank ℝ W ≤ D ∧
            ∀ Ω : Sample n m, Set.InjOn (sampleProj Ω) (W : Set (Mat n m)) →
              ∃ a, (sampleProj Ω X,X) ∈ (F Ω a).pairs

def borChartSize (n m r : ℕ) : ℕ := (r+1)^(2*(n+m))*4^(5*r*n)

/-- A common exponential list size even when the dimensions vary. -/
theorem bor_chart_size (hmn : m ≤ n) :
    (borChartSize n m r : ℝ) ≤ Real.exp (14*(r*(n:ℝ))) := by
  have t : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have f : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    exact le_trans (by norm_num : (4:ℝ) ≤ 2*2) (mul_self_le_mul_self (by norm_num) t)
  have g : (r:ℝ)+1 ≤ Real.exp r := Real.add_one_le_exp _
  unfold borChartSize
  push_cast
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) g (2*(n+m)))
    (pow_le_pow_left₀ (by norm_num) f (5*r*n)) (by positivity) (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  have mr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  linarith only [mul_le_mul_of_nonneg_left mr (Nat.cast_nonneg (α:=ℝ) r)]

end
end MatrixCompletion.Nonadaptive
