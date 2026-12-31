import Fast.SumsMask
import Fast.AtomsStep
import Fast.AtomsTests
import Fast.RawFramesModel

/-!
# All Taylor trees on a single mask

The initial scale is restricted to the deterministic list. An event is
proved for each element of the list, before using the observation norm to
choose one of them. The estimates below are independent of how many
iterations separate two retained tests.
-/

noncomputable section
namespace Fast.Sums
open Fast.RawFrames Comparison Windows Numerics Recovery Coefficients Isometry
open Comparison.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {n r K : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {Q : Jets n} {C μ p a θ : ℝ}

def Agrees (M : MatrixCompletion.Mat n n) (Q : Jets n) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ hN : IsSelfAdjoint (complexify (a⁻¹ • dilation M)),
    ∀ q (v : Fin q → Sq (2*n)), complexify (Q a q v) =
      Duhamel.coeff hN q (fun i => complexify (v i))

def base (M : MatrixCompletion.Mat n n) (a : ℝ) : Atoms.Mat n :=
  complexify (a⁻¹ • dilation M)

omit [NeZero n] in
theorem base_left (S : MatrixCompletion.CompactSVD M r) (a : ℝ) :
    Expansion.gramBlock (𝕜 := ℂ) (u S) * base M a = base M a := by
  rw [base,complexify_smul,Matrix.mul_smul,support_left]

omit [NeZero n] in
theorem base_right (S : MatrixCompletion.CompactSVD M r) (a : ℝ) :
    base M a * Expansion.gramBlock (𝕜 := ℂ) (u S) = base M a := by
  rw [base,complexify_smul,Matrix.smul_mul,support_right]

omit [NeZero n] in
theorem half_bound (ha : 0 < a) (h : ‖vector M‖ ≤ a) :
    ‖(2:ℝ)⁻¹ • base M (Windows.step a 0)‖ ≤ 1 := by
  have hn : ‖dilation M‖ ≤ a := by
    change ‖double n (vector M)‖ ≤ _
    rw [double_symm]
    exact (swap_norm (A := action (vector M)) le_rfl (ContinuousLinearMap.adjoint.norm_map (action (vector M))).le).trans
      ((op_le (vector M)).trans h)
  rw [norm_smul,base,norm_complexify,norm_smul,Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by have := step_pos ha 0; positivity), step]
  simp only [zero_add,pow_one,one_div]
  field_simp
  linarith

omit [NeZero n] in
theorem initial_tree (H : Raw.Model ℂ (u S) K (μ*r/n) p θ)
    (hc : 2 ≤ C) (ha : 0 < a) (h : ‖vector M‖ ≤ a) (Q : Jets n) :
    (fun Ω => complexify (updates M p Q Ω a).initial) ∈
      Atoms.Tree (u S) p C Gevrey.alpha Shape.leaf := by
  let N := base M (Windows.step a 0)
  let D := Expansion.compress H.family _ (half_bound ha h)
  have e : D.kernel (u S) = (2:ℝ)⁻¹ • N := by
    unfold D N
    rw [Expansion.compress_kernel,Matrix.mul_smul,base_left,Matrix.smul_mul,base_right]
  let t : Expansion.Node ℂ (RawFrames.H r) := .node .nil D .nil
  have ht (ξ) : t.inner (u S) ξ = (2:ℝ)⁻¹ • N := by
    simp [t,Expansion.Node.inner,Expansion.Branch.mat,e]
  apply subset_closedConvexHull
  refine Or.inr ⟨t,rfl,2,?_,?_⟩
  · simpa using hc
  intro Ω
  change complexify (lift Ω p _) = _
  ext i j
  rw [lift_entry]
  change ((Oriented.cross p Ω).val i j : ℂ) * N i j =
    (2:ℂ) * (((Oriented.cross p Ω).val i j : ℂ) * (t.inner (u S) (Oriented.cross p Ω)) i j)
  rw [ht, Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring


def evaluated (M : MatrixCompletion.Mat n n) (Q : Jets n) (p a : ℝ) (k : ℕ)
    (s : Shape) (Ω : Finset (Entry n)) : Atoms.Mat n :=
  complexify ((updates M p Q Ω a).eval k s)

theorem all_trees (H : Raw.Model ℂ (u S) K (μ*r/n) p θ)
    (hc : 2 ≤ C) (hC : Atoms.Covers C) (ha : 0 < a) (h : ‖vector M‖ ≤ a)
    (hq : Agrees M Q) (k : ℕ) (s : Shape) (hs : s.roots = 1) :
    evaluated M Q p a k s ∈ Atoms.Tree (u S) p C Gevrey.alpha s := by
  induction k generalizing s with
  | zero =>
    by_cases hl : s = Shape.leaf
    · subst s
      simpa only [evaluated,Recurrence.eval_start,if_true] using initial_tree H hc ha h Q
    · have e : evaluated M Q p a 0 s = 0 := by
        funext Ω; simp [evaluated,hl]
      rw [e]
      exact subset_closedConvexHull (Or.inl rfl)
  | succ k ih =>
    obtain ⟨q,w,hw,rfl⟩ := Shape.unpack_tree hs
    obtain ⟨hN,eq⟩ := hq _ (step_pos ha k)
    have hh := Atoms.coeff_step H hC hw (fun i => ih (w i) (hw i)) hN
      (base_left S (Windows.step a k)) (base_right S (Windows.step a k))
    refine Eq.mp (congrArg (· ∈ Atoms.Tree (u S) p C Gevrey.alpha (Shape.node w)) ?_) hh
    funext Ω
    dsimp only [evaluated]
    rw [Recurrence.eval_node _ _ _ hw, ← eq]

    change _ = complexify ((-2:ℝ) • lift Ω p _)
    rw [complexify_smul]
    congr 1
    ext i j
    rw [lift_entry]
    rfl

theorem tree_test (H : Raw.Model ℂ (u S) K (μ*r/n) p θ)
    (hk : 0 < K) (hc : 2 ≤ C) (hC : Atoms.Covers C) (ha : 0 < a) (h : ‖vector M‖ ≤ a)
    (hq : Agrees M Q) (k : ℕ) (s : Shape) (hs : s.roots = 1) (hd : s.degree ≤ K) :
    Term p Gevrey.alpha C Raw.B θ n (order K s.degree) (order K s.degree) s
      (fun Ω => ‖(updates M p Q Ω a).eval k s‖) := by
  have : 0 < s.degree := Nat.lt_of_lt_of_le (by omega) (Shape.roots_le s)
  let l : Oriented.Label n := .inl 0
  have ht := Atoms.tree H (by linarith : 0 ≤ C) l (order_pos hk this) rfl hd
    (all_trees H hc hC ha h hq k s hs)
  simpa only [evaluated,norm_complexify] using ht

end Fast.Sums
