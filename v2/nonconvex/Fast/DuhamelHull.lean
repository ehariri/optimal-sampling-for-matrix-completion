import Fast.DuhamelTest
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# A common convex approximation for all inputs

In finite dimensions simultaneous testing on a product of basis vectors
suffices to recover the entire continuous multilinear map. Complex separation
then puts each ordered Taylor coefficient in the closed real convex hull
of complex multiples of supported words. Thus the approximating finite
mixtures can be fixed before drawing a mask.
-/
noncomputable section
namespace Fast.Duhamel
open Gevrey Finset
open scoped Classical Nat

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {q : ℕ} {Q N : A}

abbrev Form (A : Type*) [CStarAlgebra A] (q : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin q => A) A

omit [Nontrivial A] in
private theorem word_add (q : ℕ) (D : Fin (q+1) → A)
    (b : Fin q → A) (i : Fin q) (x y : A) :
    word q D (Function.update b i (x+y)) =
      word q D (Function.update b i x) + word q D (Function.update b i y) := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [word, Fin.tail_update_zero, Function.update_self, mul_add, add_mul]
    | succ i =>
      simp only [word, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih (Fin.tail D) (Fin.tail b) i, mul_add]

omit [Nontrivial A] in
private theorem word_smul (q : ℕ) (D : Fin (q+1) → A)
    (b : Fin q → A) (i : Fin q) (c : ℂ) (x : A) :
    word q D (Function.update b i (c • x)) =
      c • word q D (Function.update b i x) := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [word, Fin.tail_update_zero, Function.update_self, mul_smul_comm, smul_mul_assoc]
    | succ i =>
      simp only [word, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        ih (Fin.tail D) (Fin.tail b) i, mul_smul_comm]

private theorem word_bound {D : Fin (q+1) → A} {σ : Tags q}
    (hd : Good Q σ D) (b : Fin q → A) :
    ‖word q D b‖ ≤ 1 * ∏ i, ‖b i‖ := by
  have h (i : Fin (q+1)) : ‖D i‖ ≤ 1 := by
    have hh := hd i
    split at hh
    · exact hh.2
    · rw [hh, norm_one]
  clear hd σ
  induction q with
  | zero => simpa [word] using h 0
  | succ q ih =>
    rw [word, one_mul, Fin.prod_univ_succ]
    refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (h _))
    · simpa only [one_mul] using ih (D := Fin.tail D) (Fin.tail b) (fun i => h i.succ)

/-- The elementary ordered product is a continuous multilinear map. -/
def wordMap {D : Fin (q+1) → A} {σ : Tags q} (hd : Good Q σ D) : Form A q :=
  let f : MultilinearMap ℂ (fun _ : Fin q => A) A := {
    toFun := word q D
    map_update_add' := by
      intro d b i x y
      have he : d = instDecidableEqFin q := Subsingleton.elim _ _
      subst d
      exact word_add q D b i x y
    map_update_smul' := by
      intro d b i c x
      have he : d = instDecidableEqFin q := Subsingleton.elim _ _
      subst d
      exact word_smul q D b i c x }
  f.mkContinuous 1 (word_bound hd)

/-- A scalar multiple of one elementary product with at least one active
slot. The multiplier includes the complex phase. -/
def atoms (Q : A) (q : ℕ) (M : ℝ) : Set (Form A q) :=
  {U | ∃ σ ∈ active q, ∃ D, Good Q σ D ∧
      ∃ c : ℂ, ‖c‖ ≤ M ∧ ∀ b, U b = c • word q D b}

omit [Nontrivial A] in
theorem zero_atom (Q : A) (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ∈ atoms Q q M := by
  refine ⟨fun _ => true, ?_, fun _ => 0, ?_, 0, by simpa, fun b => by simp⟩
  · apply mem_erase.mpr
    exact ⟨fun h => by simpa using congrFun h 0, mem_univ _⟩
  · intro i
    simp

private theorem phase (z : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℂ, ‖c‖ ≤ M ∧ RCLike.re (c*z) = M * ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simpa, by simp [hz]⟩
  have h := norm_pos_iff.mpr hz
  refine ⟨((M/‖z‖ : ℝ) : ℂ) * (starRingEnd ℂ) z, ?_, ?_⟩
  · rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hM h.le), div_mul_cancel₀ _ h.ne']
  · change (↑(M/‖z‖) * (starRingEnd ℂ) z * z : ℂ).re = M * ‖z‖
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj, ← Complex.sq_norm,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp

variable [FiniteDimensional ℂ A]

omit [Nontrivial A] in
private theorem test_representation (L : Form A q →L[ℂ] ℂ) :
    ∃ (b : (Fin q → Fin (Module.finrank ℂ A)) → Fin q → A)
      (T : ((Fin q → Fin (Module.finrank ℂ A)) → A) →L[ℂ] ℂ),
      ∀ U : Form A q, T (fun i => U (b i)) = L U := by
  let e := Module.finBasis ℂ A
  let b (j : Fin q → Fin (Module.finrank ℂ A)) (i : Fin q) := e (j i)
  let eval : Form A q →ₗ[ℂ] ((Fin q → Fin (Module.finrank ℂ A)) → A) := {
    toFun U j := U (b j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval := by
    intro U V h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => e) fun j => congrFun h j
  obtain ⟨left,hleft⟩ := eval.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨b, L.comp left.toContinuousLinearMap, fun U => ?_⟩
  change L ((left.comp eval) U) = L U
  rw [hleft]
  rfl

/-- A closed-hull bound for a single coefficient as a map on all inputs.
There are no choices that depend on the eventual arguments. -/
theorem coeff_mem (hN : IsSelfAdjoint N) (hl : Q*N=N) (hr : N*Q=N)
    (q : ℕ) {M : ℝ} (hM : 0 < M) (hcost : 3^(q+1) * moment q ≤ M) :
    coeff hN q ∈ closure (convexHull ℝ (atoms Q q M)) := by
  by_contra hx
  obtain ⟨L,u,hu,ht⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ (atoms Q q M)).closure isClosed_closure hx
  have h (v : Form A q) (hv : v ∈ atoms Q q M) : RCLike.re (L v) < u :=
    hu v (subset_closure (subset_convexHull ℝ _ hv))
  have hu0 : 0 < u := by simpa using h 0 (zero_atom Q q hM.le)
  obtain ⟨b,T,hT⟩ := test_representation L
  have test (σ : Tags q) (hs : σ ∈ active q) (D : Fin (q+1) → A) (hd : Good Q σ D) :
      ‖T (fun i => word q D (b i))‖ ≤ u/M := by
    let U := wordMap hd
    change ‖T (fun i => U (b i))‖ ≤ u / M
    rw [hT, le_div_iff₀ hM, mul_comm]
    obtain ⟨c,hc,he⟩ := phase (L U) hM.le
    have hv : c • U ∈ atoms Q q M := ⟨σ, hs, D, hd, c, hc, fun _ => rfl⟩
    have hh := h _ hv
    rw [map_smul, smul_eq_mul, he] at hh
    exact hh.le
  have hb := coeff_test hN hl hr q b T (div_nonneg hu0.le hM.le) test
  rw [hT] at hb
  exact ht.not_ge ((RCLike.re_le_norm _).trans (hb.trans
    ((mul_le_mul_of_nonneg_right hcost (div_nonneg hu0.le hM.le)).trans_eq
      (mul_div_cancel₀ _ hM.ne'))))

theorem gevrey_hull :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N Q : A) (hN : IsSelfAdjoint N),
      Q*N = N → N*Q = N → ∀ q : ℕ,
      coeff hN q ∈ closure (convexHull ℝ (atoms Q q (C^(q+1) * (q ! : ℝ)^alpha))) := by
  obtain ⟨C,hC,h⟩ := moment_growth
  have cp := zero_lt_one.trans_le hC
  refine ⟨3*C, one_le_mul_of_one_le_of_one_le (by norm_num) hC, ?_⟩
  intro N Q hN hl hr q
  apply coeff_mem hN hl hr q (by positivity)
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h q) (by positivity)

end Fast.Duhamel
