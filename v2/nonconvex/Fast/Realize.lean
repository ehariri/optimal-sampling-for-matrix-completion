import Fast.RealizeProduct
import Fast.ExpansionNorm

/-!
# Supported Duhamel words are single decorated nodes

Compress a supported contraction by the analysis map of the frame.
Only the Bessel inequality and the two-sided support equality enter.
Every slot, including the distinguished active slot, is chosen
independently of the mask.
-/

noncomputable section
namespace Fast.Expansion
open Coefficients Finset
open scoped Classical Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {X 𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype X] {u : X → E} {h : ℝ}

def frameMap (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (u : X → E) :
    E →ₗ[𝕜] EuclideanSpace 𝕜 X :=
  (EuclideanSpace.equiv X 𝕜).symm.toLinearMap.comp
    (LinearMap.pi fun x => innerₛₗ 𝕜 (u x))

theorem frameMap_bound (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h) (v : E) :
    ‖frameMap 𝕜 u v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum fun x _ => ?_).trans (H.total v)
  change ‖⟪u x,v⟫_𝕜‖^2 ≤ RCLike.re ⟪v,⟪u x,v⟫_𝕜 • u x⟫_𝕜
  rw [inner_re_symm,inner_smul_left,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]

variable [FiniteDimensional 𝕜 E]

theorem frameMap_adjoint (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    (w : EuclideanSpace 𝕜 X) :
    ‖LinearMap.adjoint (frameMap 𝕜 u) w‖ ≤ ‖w‖ := by
  let v := LinearMap.adjoint (frameMap 𝕜 u) w
  have hv : ‖v‖^2 ≤ ‖w‖ * ‖v‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    change RCLike.re ⟪LinearMap.adjoint (frameMap 𝕜 u) w,v⟫_𝕜 ≤ _
    rw [LinearMap.adjoint_inner_left]
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (frameMap_bound H _) (norm_nonneg _)))
  change ‖v‖ ≤ _
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - ‖v‖)]

def compress (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    (D : Matrix X X 𝕜) (hd : ‖D‖ ≤ 1) : Slot 𝕜 E := by
  refine ⟨(LinearMap.adjoint (frameMap 𝕜 u)).comp
    ((Matrix.toEuclideanLin D).comp (frameMap 𝕜 u)),?_⟩
  intro v
  refine (frameMap_adjoint H (Matrix.toEuclideanLin D (frameMap 𝕜 u v))).trans ?_
  exact (Matrix.l2_opNorm_mulVec D (frameMap 𝕜 u v)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hd).trans (frameMap_bound H v))

theorem compress_kernel (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    (D : Matrix X X 𝕜) (hd : ‖D‖ ≤ 1) :
    (compress H D hd).kernel u = gramBlock u * D * gramBlock u := by
  ext i j
  change ⟪u i, LinearMap.adjoint (frameMap 𝕜 u)
    (Matrix.toEuclideanLin D (frameMap 𝕜 u (u j)))⟫_𝕜 = _
  rw [LinearMap.adjoint_inner_right,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_assoc,
    Matrix.mul_apply]
  apply sum_congr rfl
  intro l _
  change (∑ m, D l m * ⟪u m,u j⟫_𝕜) * star ⟪u l,u i⟫_𝕜 =
    ⟪u i,u l⟫_𝕜 * (∑ m, D l m * ⟪u m,u j⟫_𝕜)
  rw [← starRingEnd_apply,inner_conj_symm,mul_comm]


theorem lift_slots (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    {q : ℕ} {σ : Duhamel.Tags q} {D : Fin (q+1) → Matrix X X 𝕜}
    (hd : Duhamel.Good (gramBlock u) σ D) :
    ∃ d : Fin (q+1) → Option (Slot 𝕜 E), (∀ i, (d i).isSome = σ i) ∧
      (fun i => slotKernel u (d i)) = D := by
  have hp : ∀ i, ∃ d : Option (Slot 𝕜 E), d.isSome = σ i ∧ slotKernel u d = D i := by
    intro i
    have hi := hd i
    cases he : σ i with
    | false =>
      rw [he,if_neg (by decide)] at hi
      exact ⟨none,rfl,hi.symm⟩
    | true =>
      rw [he,if_pos rfl] at hi
      exact ⟨some (compress H (D i) hi.2),rfl,(compress_kernel H _ _).trans hi.1⟩
  choose d h1 h2 using hp
  exact ⟨d,h1,funext h2⟩

/-- An alternating product with at least one supported slot is the
inside of one node, simultaneously for every symmetric real mask. -/
theorem realize (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    {q : ℕ} (b : Fin q → Node 𝕜 E) {σ : Duhamel.Tags q}
    {D : Fin (q+1) → Matrix X X 𝕜} (ha : ∃ i, σ i = true)
    (hd : Duhamel.Good (gramBlock u) σ D) :
    ∃ t : Node 𝕜 E, t.semantic = Shape.node (fun i => (b i).semantic) ∧
      ∀ ξ : Mask X, t.inner u ξ = Duhamel.word q D (fun i => (b i).mat u ξ) := by
  obtain ⟨d,hs,he⟩ := lift_slots H hd
  obtain ⟨i,hi⟩ := ha
  obtain ⟨t,ht,hm⟩ := realize_optional (X := X) b d ⟨i,(hs i).trans hi⟩
  rw [semanticFrame_pack] at ht
  exact ⟨t,ht,fun ξ => (hm u ξ).trans (by rw [he])⟩

theorem realize_mat (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    {q : ℕ} (b : Fin q → Node 𝕜 E) {σ : Duhamel.Tags q}
    {D : Fin (q+1) → Matrix X X 𝕜} (ha : ∃ i, σ i = true)
    (hd : Duhamel.Good (gramBlock u) σ D) :
    ∃ t : Node 𝕜 E, t.semantic = Shape.node (fun i => (b i).semantic) ∧
      t.mat u = masked (fun ξ => Duhamel.word q D (fun i => (b i).mat u ξ)) := by
  obtain ⟨t,ht,hm⟩ := realize H b ha hd
  exact ⟨t,ht,congrArg masked (funext hm)⟩

/-- Child-specific adjoints. A reflected child still has the same
multiset of arities, even when its semantic order changes. -/
theorem realize_adjoint (H : Cycle.Family (fun x => Cycle.gram 𝕜 (u x)) h)
    {q : ℕ} (b : Fin q → Node 𝕜 E) (a : Fin q → Bool) {σ : Duhamel.Tags q}
    {D : Fin (q+1) → Matrix X X 𝕜} (ha : ∃ i, σ i = true)
    (hd : Duhamel.Good (gramBlock u) σ D) :
    ∃ t : Node 𝕜 E, t.semantic = Shape.node
        (fun i => if a i then (b i).semantic.mirror else (b i).semantic) ∧
      ∀ ξ : Mask X, t.inner u ξ = Duhamel.word q D
        (fun i => if a i then ((b i).mat u ξ)ᴴ else (b i).mat u ξ) := by
  obtain ⟨t,ht,hm⟩ := realize H (fun i => if a i then (b i).dual else b i) ha hd
  refine ⟨t,ht.trans (congrArg Shape.node (funext fun i => ?_)),
    fun ξ => (hm ξ).trans (congrArg (Duhamel.word q D) (funext fun i => ?_))⟩
  all_goals cases h : a i <;> simp

end Fast.Expansion

