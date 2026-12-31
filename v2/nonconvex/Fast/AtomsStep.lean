import Fast.AtomsForest
import Fast.DuhamelHull
import Fast.DuhamelMatrix
import Fast.Realize

/-!
# One masked coefficient in the tree hull

A common deterministic form is selected in the closed convex hull
of supported words. Each child is a whole function on masks. Both
hull arguments are taken in their original function spaces.
-/

noncomputable section
namespace Fast.Atoms
open Finset Oriented Coefficients Expansion
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n q K : ℕ} {p α C h θ M : ℝ} {u : Label n → E}
    {w : Fin q → Shape} {x : Fin q → Rand n}

/-- Apply the same mask already used by every child. -/
def maskMap (n : ℕ) (p : ℝ) : Rand n →L[ℂ] Rand n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A Ω => masked (fun _ => A Ω) (cross p Ω)
    map_add' := by
      intro A B
      ext Ω i j
      simp [masked,mul_add]
    map_smul' := by
      intro z A
      ext Ω i j
      simp [masked,mul_left_comm] }

/-- Multilinearity in the children. -/
def stepMap (p : ℝ) (Q : Duhamel.Form (Mat n) q) : Mult (Rand n) q :=
  ((-2 : ℂ) • maskMap n p).compContinuousMultilinearMap (pointwise Q)

/-- Linearity in the common deterministic form, keeping the children fixed. -/
def formMap (p : ℝ) (x : Fin q → Rand n) : Duhamel.Form (Mat n) q →L[ℝ] Rand n :=
  let eval : Duhamel.Form (Mat n) q →L[ℂ] Rand n :=
    ContinuousLinearMap.pi fun Ω => ContinuousMultilinearMap.apply ℂ (fun _ : Fin q => Mat n)
      (Mat n) (fun i => x i Ω)
  (((-2 : ℂ) • maskMap n p).comp eval).restrictScalars ℝ

theorem formMap_eq (p : ℝ) (x : Fin q → Rand n) (Q : Duhamel.Form (Mat n) q) :
    formMap p x Q = stepMap p Q x := rfl

theorem stepMap_apply (p : ℝ) (Q : Duhamel.Form (Mat n) q)
    (x : Fin q → Rand n) (Ω : Finset (Entry n)) :
    stepMap p Q x Ω = (-2 : ℂ) • masked (fun _ => Q (fun i => x i Ω)) (cross p Ω) := rfl

theorem stepMap_real (p : ℝ) (Q : Duhamel.Form (Mat n) q) (x : Fin q → Rand n) :
    (fun Ω => (-2 : ℝ) • masked (fun _ => Q (fun i => x i Ω)) (cross p Ω)) =
    stepMap p Q x := by
  funext Ω
  rw [stepMap_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num

theorem masked_smul {X : Type} (A : Matrix X X ℂ) (c : ℂ) (ξ : Mask X) :
    masked (fun _ => c • A) ξ = c • masked (fun _ => A) ξ := by
  ext i j
  simp [masked,mul_left_comm]

variable [FiniteDimensional ℂ E]

/-- Align a concrete decidable equality in the Duhamel algebra
with the abstract equality used to compile the trace. -/
private theorem realize_decidable {X : Type} [Fintype X] [d : DecidableEq X] {v : X → E}
    (H : Cycle.Family (fun x => Cycle.gram ℂ (v x)) h) (b : Fin q → Node ℂ E)
    {σ : Duhamel.Tags q} {D : Fin (q+1) → Matrix X X ℂ} (ha : ∃ i, σ i = true)
    (hd : Duhamel.Good (gramBlock v) σ D) :
    ∃ t : Node ℂ E, t.semantic = Shape.node (fun i => (b i).semantic) ∧
      ∀ ξ : Mask X, t.inner v ξ = Duhamel.word q D (fun i => (b i).mat v ξ) := by
  have he : d = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst d
  exact realize H b ha hd

theorem atom_word (H : Raw.Model ℂ u K h p θ)
    {Q : Duhamel.Form (Mat n) q} (hQ : Q ∈ Duhamel.atoms (gramBlock u) q M)
    (b : Fin q → Node ℂ E) :
    ∃ t : Node ℂ E, t.semantic = Shape.node (fun i => (b i).semantic) ∧
      ∃ c : ℂ, ‖c‖ ≤ M ∧ ∀ Ω,
        stepMap p Q (fun i Ω => (b i).mat u (cross p Ω)) Ω =
        (-2 : ℂ) • c • t.mat u (cross p Ω) := by
  obtain ⟨σ,hs,D,hd,c,hc,hword⟩ := hQ
  obtain ⟨t,ht,hm⟩ := realize_decidable H.family b (Duhamel.active_hit hs) hd
  refine ⟨t,ht,c,hc,fun Ω => ?_⟩
  rw [stepMap_apply,hword,masked_smul,← hm]
  rfl


theorem atom_step (H : Raw.Model ℂ u K h p θ) (hC : 0 ≤ C)
    (hw : ∀ i, (w i).roots = 1) (hx : ∀ i, x i ∈ Tree u p C α (w i))
    {Q : Duhamel.Form (Mat n) q} (hQ : Q ∈ Duhamel.atoms (gramBlock u) q M)
    (hM : 2*M ≤ C^(q+1) * (q.factorial : ℝ)^α) :
    stepMap p Q x ∈ Tree u p C α (Shape.node w) := by
  apply multilinear (S := trees u p C α (Shape.node w)) _ hx (Or.inl rfl)
  intro b hb z hz
  obtain ⟨t,ht,c,hc,he⟩ := atom_word H hQ b
  rw [funext hb] at ht
  refine Or.inr ⟨t,ht,z * ((-2 : ℂ) * c),?_,?_⟩
  · rw [norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,cost_node C α hw,mul_comm]
    rw [cost_pack] at hz
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans hM)
      hz (norm_nonneg _) (by positivity)
  · intro Ω
    rw [Pi.smul_apply,he,mul_smul,mul_smul]

/-- The common form and all the child functions may each be closed
convex mixtures. This includes degree-zero input to the form. -/
theorem step (H : Raw.Model ℂ u K h p θ) (hC : 0 ≤ C)
    (hw : ∀ i, (w i).roots = 1) (hx : ∀ i, x i ∈ Tree u p C α (w i))
    {Q : Duhamel.Form (Mat n) q}
    (hQ : Q ∈ closedConvexHull ℝ (Duhamel.atoms (gramBlock u) q M))
    (hM : 2*M ≤ C^(q+1) * (q.factorial : ℝ)^α) :
    (fun Ω => (-2 : ℝ) • masked (fun _ => Q (fun i => x i Ω)) (cross p Ω)) ∈
      Tree u p C α (Shape.node w) := by
  rw [stepMap_real,← formMap_eq]
  apply Mixtures.linear (formMap p x) hQ
  intro R hR
  exact atom_step H hC hw hx hR hM

/-- A leaf uses the unique empty tuple and one supported slot. -/
theorem leaf (H : Raw.Model ℂ u K h p θ) (hC : 0 ≤ C)
    {Q : Duhamel.Form (Mat n) 0}
    (hQ : Q ∈ closedConvexHull ℝ (Duhamel.atoms (gramBlock u) 0 M))
    (hM : 2*M ≤ C) :
    (fun Ω => (-2 : ℝ) • masked (fun _ => Q Fin.elim0) (cross p Ω)) ∈
      Tree u p C α Shape.leaf := by
  have a := step (w := Fin.elim0) (x := Fin.elim0) (α := α) H hC
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hQ (by simpa using hM)
  have e : Shape.node (q := 0) Fin.elim0 = Shape.leaf := by
    simp [Shape.node,Shape.pack,Shape.packList,Shape.leaf]
  have f (Ω : Finset (Entry n)) :
      (fun i : Fin 0 => (Fin.elim0 i : Rand n) Ω) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [e,f] using a




/-- One normalization for every matrix size, including the factor two
from the common mask update. -/
structure Covers (C : ℝ) : Prop where
  one : 1 ≤ C
  cost : ∀ q : ℕ, 2 * (3^(q+1) * Duhamel.moment q) ≤
    C^(q+1) * (q.factorial : ℝ)^Gevrey.alpha

theorem covers_exists : ∃ C : ℝ, Covers C := by
  obtain ⟨A,hA,ha⟩ := Duhamel.moment_growth
  have a := zero_lt_one.trans_le hA
  refine ⟨2*(3*A),⟨by linarith,fun q => ?_⟩⟩
  have hp : (2:ℝ) ≤ 2^(q+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ q+1))
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc (3^(q+1) : ℝ)]
  exact mul_le_mul hp (mul_le_mul_of_nonneg_left (ha q) (by positivity))
    (mul_nonneg (by positivity) (Duhamel.moment_nonneg q)) (by positivity)

theorem Covers.mono {D : ℝ} (hc : Covers C) (h : C ≤ D) : Covers D := by
  refine ⟨hc.one.trans h, fun q => (hc.cost q).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hc.one) h _) (by positivity)

theorem Covers.hull (hc : Covers C) {A : Type*} [CStarAlgebra A] [Nontrivial A]
    [FiniteDimensional ℂ A] {N P : A} (hN : IsSelfAdjoint N) (hl : P*N = N)
    (hr : N*P = N) (q : ℕ) :
    Duhamel.coeff hN q ∈ closedConvexHull ℝ (Duhamel.atoms P q
      (C^(q+1) * (q.factorial : ℝ)^Gevrey.alpha / 2)) := by
  rw [closedConvexHull_eq_closure_convexHull]
  have hC := zero_lt_one.trans_le hc.one
  have hf : 0 < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  exact Duhamel.coeff_mem hN hl hr q (by positivity) (by linarith [hc.cost q])

variable [NeZero n] {N : Mat n}

/-- Direct form of the update for the Gevrey coefficient. -/
theorem coeff_step (H : Raw.Model ℂ u K h p θ) (hc : Covers C)
    (hw : ∀ i, (w i).roots = 1) (hx : ∀ i, x i ∈ Tree u p C Gevrey.alpha (w i))
    (hN : IsSelfAdjoint N) (hl : gramBlock u * N = N) (hr : N * gramBlock u = N) :
    (fun Ω => (-2 : ℝ) • masked
      (fun _ => Duhamel.coeff hN q (fun i => x i Ω)) (cross p Ω)) ∈
      Tree u p C Gevrey.alpha (Shape.node w) :=
  step H (zero_le_one.trans hc.one) hw hx (hc.hull hN hl hr q) (by linarith)

/-- The constant term of the same filter, without a positive-arity assumption. -/
theorem coeff_leaf (H : Raw.Model ℂ u K h p θ) (hc : Covers C)
    (hN : IsSelfAdjoint N) (hl : gramBlock u * N = N) (hr : N * gramBlock u = N) :
    (fun Ω => (-2 : ℝ) • masked (fun _ => Duhamel.response N - N) (cross p Ω)) ∈
      Tree u p C Gevrey.alpha Shape.leaf := by
  rw [← Duhamel.coeff_const hN Fin.elim0]
  exact leaf H (zero_le_one.trans hc.one) (hc.hull hN hl hr 0)
    (by norm_num; linarith)

end Fast.Atoms

