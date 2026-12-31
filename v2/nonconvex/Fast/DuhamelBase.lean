import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.NoncommRing

/-!
# Ordered Duhamel expansion with factorial remainders

All orders are proved for noncommuting operators in a complex C*-algebra.
Time is a signed real frequency. Each integral uses the same interval
[0,1], passing the rescaled time to the remaining factors. Thus the
factorial appears by integrating a scalar monomial at each step.
-/
noncomputable section
namespace Fast.Duhamel
open NormedSpace MeasureTheory
open scoped Nat Interval

variable {A : Type*} [CStarAlgebra A]

def wave (N : A) (t : ℝ) := exp ℝ (t • (Complex.I • N))

theorem wave_continuous (N : A) : Continuous (wave N) :=
  exp_continuous.comp (continuous_id.smul continuous_const)

@[simp] theorem wave_zero (N : A) : wave N 0 = 1 := by simp [wave]

theorem wave_unitary {N : A} (hN : IsSelfAdjoint N) (t : ℝ) :
    wave N t ∈ unitary A := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_smul, hN.star_eq, star_trivial,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg]

theorem wave_norm [Nontrivial A] {N : A} (hN : IsSelfAdjoint N) (t : ℝ) :
    ‖wave N t‖ = 1 := CStarRing.norm_of_mem_unitary (wave_unitary hN t)

/-- One insertion of an operator into the ordered integral. -/
def insertOp (N B : A) (F : ℝ → A) (t : ℝ) : A :=
  ∫ s : ℝ in 0..1, wave N ((1-s)*t) * (t • (Complex.I • B)) * F (s*t)

theorem insert_integrable (N B : A) {F : ℝ → A} (hF : Continuous F) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => wave N ((1-s)*t) * (t • (Complex.I • B)) * F (s*t))
      volume 0 1 := by
  apply Continuous.intervalIntegrable
  have := wave_continuous N
  fun_prop

theorem insert_continuous (N B : A) {F : ℝ → A} (hF : Continuous F) :
    Continuous (insertOp N B F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s : ℝ => wave N ((1-s)*t) * (t • (Complex.I • B)) * F (s*t))
  · have := wave_continuous N
    unfold Function.uncurry
    fun_prop
  · exact continuous_const

theorem wave_deriv (N B : A) (t s : ℝ) :
    HasDerivAt (fun z : ℝ => wave N ((1-z)*t) * wave (N+B) (z*t))
      (wave N ((1-s)*t) * (t • (Complex.I • B)) * wave (N+B) (s*t)) s := by
  have d₁ : HasDerivAt (fun z : ℝ => (1-z)*t) (-t) s := by
    simpa using (((hasDerivAt_id' s).const_sub 1).mul_const t)
  have d₂ : HasDerivAt (fun z : ℝ => z*t) t s := by
    simpa using ((hasDerivAt_id' s).mul_const t)
  have h₁ := (hasDerivAt_exp_smul_const (Complex.I • N) ((1-s)*t)).scomp s d₁
  have h₂ := (hasDerivAt_exp_smul_const' (Complex.I • (N+B)) (s*t)).scomp s d₂
  convert h₁.mul h₂ using 1
  simp only [Function.comp_apply, wave, neg_smul, smul_add,
    mul_smul_comm, smul_mul_assoc, neg_mul, mul_add, add_mul, mul_assoc]
  abel

/-- Fundamental theorem of calculus, with no commutativity of N and B. -/
theorem wave_sub (N B : A) (t : ℝ) :
    wave (N+B) t - wave N t = insertOp N B (wave (N+B)) t := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => wave_deriv N B t s) (insert_integrable N B (wave_continuous _) t)
  simpa [insertOp] using he.symm

/-- General terminal operator Z. Set Z=N for a Taylor coefficient and
Z=N+B for the exact remainder after q ordered insertions. -/
def term (N Z : A) : (q : ℕ) → (Fin q → A) → ℝ → A
  | 0, _ => wave Z
  | q+1, b => insertOp N (b 0) (term N Z q (Fin.tail b))

theorem term_continuous (N Z : A) (q : ℕ) (b : Fin q → A) :
    Continuous (term N Z q b) := by
  induction q with
  | zero => exact wave_continuous Z
  | succ q ih => exact insert_continuous _ _ (ih _)


theorem insert_add (N B : A) {F G : ℝ → A} (hF : Continuous F) (hG : Continuous G) :
    insertOp N B (F+G) = insertOp N B F + insertOp N B G := by
  funext t
  simp only [insertOp, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (insert_integrable N B hF t)
    (insert_integrable N B hG t)

/-- Exact recurrence between successive remainders. -/
theorem term_split (N B : A) (q : ℕ) :
    term N (N+B) q (fun _ => B) =
      term N N q (fun _ => B) + term N (N+B) (q+1) (fun _ => B) := by
  induction q with
  | zero =>
    funext t
    exact (sub_eq_iff_eq_add'.mp (wave_sub N B t))
  | succ q ih =>
    change insertOp N B (term N (N+B) q (fun _ => B)) =
      insertOp N B (term N N q (fun _ => B)) +
      insertOp N B (term N (N+B) (q+1) (fun _ => B))
    rw [ih, insert_add _ _ (term_continuous ..) (term_continuous ..)]

theorem term_add (N Z : A) (q : ℕ) (b : Fin q → A) (i : Fin q) (x y : A) :
    term N Z q (Function.update b i (x+y)) =
      term N Z q (Function.update b i x) + term N Z q (Function.update b i y) := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases with
    | zero =>
      funext t
      simp only [term, Fin.tail_update_zero, Function.update_self, insertOp,
        Pi.add_apply, smul_add, mul_add, add_mul]
      exact intervalIntegral.integral_add (insert_integrable N x (term_continuous ..) t)
        (insert_integrable N y (term_continuous ..) t)
    | succ i =>
      simp only [term, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih (Fin.tail b) i]
      exact insert_add _ _ (term_continuous ..) (term_continuous ..)

theorem term_smul (N Z : A) (q : ℕ) (b : Fin q → A) (i : Fin q) (c : ℂ) (x : A) :
    term N Z q (Function.update b i (c • x)) =
      c • term N Z q (Function.update b i x) := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases with
    | zero =>
      funext t
      simp only [term, Fin.tail_update_zero, Function.update_self, insertOp,
        Pi.smul_apply, smul_comm Complex.I c, smul_comm t c, mul_smul_comm, smul_mul_assoc,
        intervalIntegral.integral_smul]
    | succ i =>
      funext t
      simp only [term, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih (Fin.tail b) i, insertOp, Pi.smul_apply, mul_smul_comm,
        intervalIntegral.integral_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The hypothesis used to put a second norm (for example the Frobenius
norm) on a single insertion. The ambient algebra norm remains the operator norm. -/
def Ideal (T : A →L[ℂ] F) : Prop :=
  ∀ X Y Z, ‖T (X*Y*Z)‖ ≤ ‖X‖ * ‖T Y‖ * ‖Z‖

theorem ideal_id : Ideal (ContinuousLinearMap.id ℂ A) := by
  intro X Y Z
  exact (norm_mul_le (X*Y) Z).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le X Y) (norm_nonneg Z))

variable [Nontrivial A] {N Z : A}

private theorem head_bound {T : A →L[ℂ] F} (hT : Ideal T) (hN : IsSelfAdjoint N)
    (q : ℕ) (B : A) (b : Fin q → A) (t : ℝ)
    (tail : ∀ r : ℝ, ‖term N Z q b r‖ ≤ |r|^q / (q ! : ℝ) * ∏ i, ‖b i‖) :
    ‖T (insertOp N B (term N Z q b) t)‖ ≤
      |t|^(q+1) / ((q+1)! : ℝ) * (‖T B‖ * ∏ i, ‖b i‖) := by
  let c := (|t|^(q+1) / (q ! : ℝ)) * (‖T B‖ * ∏ i, ‖b i‖)
  unfold insertOp
  rw [← T.intervalIntegral_comp_comm (insert_integrable _ _ (term_continuous ..) _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s^q * c)
    (by norm_num : (0:ℝ) ≤ 1) ?_ ((by fun_prop : Continuous (fun s : ℝ => s^q*c)).intervalIntegrable ..)).trans_eq ?_
  · exact Filter.Eventually.of_forall fun s hs => by
      refine (hT _ _ _).trans ?_
      rw [wave_norm hN, one_mul, ← Complex.coe_smul, map_smul, map_smul, norm_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
      refine (mul_le_mul_of_nonneg_left (tail (s*t)) (by positivity)).trans_eq ?_
      rw [abs_mul, abs_of_pos hs.1]
      unfold c
      ring
  · rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_succ]
    unfold c
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Operator norm bound uniform in both spectral arguments. -/
theorem term_bound (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (q : ℕ) (b : Fin q → A) (t : ℝ) :
    ‖term N Z q b t‖ ≤ |t|^q / (q ! : ℝ) * ∏ i, ‖b i‖ := by
  induction q generalizing t with
  | zero => simp [term, wave_norm hZ]
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    exact head_bound ideal_id hN q (b 0) (Fin.tail b) t (ih (Fin.tail b))

/-- As above, with one factor and the resulting output in a second norm. -/
theorem term_ideal {T : A →L[ℂ] F} (hT : Ideal T)
    (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z) (q : ℕ) (B : A) (t : ℝ) :
    ‖T (term N Z (q+1) (fun _ => B) t)‖ ≤
      |t|^(q+1) / ((q+1)! : ℝ) * (‖T B‖ * ‖B‖^q) := by
  simpa only [term, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    head_bound hT hN q B (fun _ => B) t (term_bound hN hZ q _)

end Fast.Duhamel
