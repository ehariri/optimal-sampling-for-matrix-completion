import Fast.Atoms

/-!
# Operator tests on all limits of mixtures
-/
noncomputable section
namespace Fast.Atoms
open Finset Oriented Coefficients Expansion
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n k K : ℕ} {p α C h θ : ℝ}
    {u : Label n → E} {s : Shape} {X : Rand n}

theorem mix_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |‖a • x + b • y‖| ≤ a * ‖x‖ + b * ‖y‖ := by
  rw [abs_of_nonneg (norm_nonneg _)]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]

theorem tree (H : Raw.Model ℂ u K h p θ) (hC : 0 ≤ C)
    (o : Label n) (hk : 0 < k) (ho : k = Comparison.order K s.degree)
    (hd : s.degree ≤ K) (hx : X ∈ Tree u p C α s) :
    Term p α C Raw.B θ n k k s (fun Ω => ‖X Ω‖) := by
  refine Mixtures.via_hull hx (fun y Ω => ‖y Ω‖)
    (continuous_pi fun Ω => (continuous_apply Ω).norm)
    (fun y z a b ha hb _ Ω => mix_norm (y Ω) (z Ω) a b ha hb) ?_
  intro Y hy
  rcases hy with rfl|⟨t,rfl,z,hz,he⟩
  · simpa using (Term.zero (I := Entry n) (p := p) (α := α) (C := C)
      (B := Raw.B) (θ := θ) (n := n) (k := k) (t := k) (u := s))
  refine Term.dominated (Raw.tree_term H o t hk ho hd (local_cost hC α t.semantic)) ?_
  intro Ω
  dsimp only
  rw [he,norm_smul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (le_abs_self _)

variable {J : Type} [Fintype J] {W : Matrix (Label n) J ℂ}

def read (W : Matrix (Label n) J ℂ) (o : Label n)
    (p h : ℝ) (a : Raw.Test) (Ω : Finset (Entry n)) (M : Mat n) :=
  match a with
  | .all => M * W
  | .coord => ((Real.sqrt h)⁻¹ : ℝ) • pinned (M * W) o
  | .sample => sampled (M * W) (cross p Ω) o

def test (W : Matrix (Label n) J ℂ) (o : Label n)
    (p h : ℝ) (a : Raw.Test) (Ω : Finset (Entry n)) :
    Mat n →L[ℂ] Matrix (Label n) J ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := read W o p h a Ω
    map_add' := by
      intro A B
      cases a <;> simp [read, sampled, Expansion.pinned, Matrix.add_mul,Matrix.mul_add,smul_add]
    map_smul' := by
      intro z A
      cases a <;> simp [read, sampled, Expansion.pinned, Matrix.smul_mul,Matrix.mul_smul,smul_comm z] }

theorem test_apply (o : Label n) (p h : ℝ) (a : Raw.Test) (Ω : Finset (Entry n)) (M : Mat n) :
    ‖test W o p h a Ω M‖ = Raw.eval o h a (cross p Ω) (M * W) := by
  change ‖read W o p h a Ω M‖ = _
  cases a <;> simp [read,Raw.eval,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_eq_mul_inv,mul_comm]


theorem forest (H : Raw.Model ℂ u K h p θ) (hh : 0 < h) (hC : 0 ≤ C)
    (o : Label n) (hk : 0 < k) (ho : k = Comparison.order K s.degree)
    (hd : 0 < s.degree) (hd' : s.degree ≤ K) (hx : X ∈ Forest u p C α s)
    (hW : W * Wᴴ = gramBlock u) (a : Raw.Test) :
    Term p α C Raw.B θ n k 1 s
      (fun Ω => Raw.eval o h a (cross p Ω) (X Ω * W)) := by
  let L := test W o p h a
  have hm (y z : Rand n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (_ : a+b = 1) (Ω : Finset (Entry n)) :
      |‖L Ω ((a • y + b • z) Ω)‖| ≤ a * ‖L Ω (y Ω)‖ + b * ‖L Ω (z Ω)‖ := by
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    change |‖((L Ω).restrictScalars ℝ) (a • y Ω + b • z Ω)‖| ≤ _
    rw [map_add,map_smul,map_smul]
    exact mix_norm _ _ _ _ ha hb
  have e (Ω) : Raw.eval o h a (cross p Ω) (X Ω * W) = ‖L Ω (X Ω)‖ :=
    (test_apply ..).symm
  simp_rw [e]
  refine Mixtures.via_hull hx (fun y Ω => ‖L Ω (y Ω)‖)
    (continuous_pi fun Ω => ((L Ω).continuous.comp (continuous_apply Ω)).norm) hm ?_

  intro Y hy
  rcases hy with rfl|⟨ts,rfl,z,hz,he⟩
  · simpa using (Term.zero (I := Entry n) (p := p) (α := α) (C := C)
      (B := Raw.B) (θ := θ) (n := n) (k := k) (t := 1) (u := s))
  refine Term.dominated (Raw.frame_term H hh o ts hk ho hd hd' hW a
    (local_cost hC α (Raw.semantic ts))) ?_
  intro Ω
  dsimp only
  rw [he,map_smul,norm_smul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  change cost C α (Raw.semantic ts) * ‖test W o p h a Ω _‖ ≤ _
  rw [test_apply]
  exact le_abs_self _

end Fast.Atoms
