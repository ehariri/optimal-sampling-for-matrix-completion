import Fast.RectSteps
import Fast.RectCoreEntries
import Fast.RuntimePrimitives

/-!
# Physical factors and the sparse residual

The factors live in the two original coordinate spaces. The sparse
operator and its transpose are evaluated by a scatter over the
observed set. Each scatter writes at one coordinate. The ambient
matrices appear only on the right side of the simulation identities.
-/

open scoped RealInnerProductSpace InnerProduct
open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect Fast.RectTrajectory
open ContinuousLinearMap Finset
noncomputable section
namespace Fast.RectCost

variable {a b N r l : ℕ}

structure Factors (a b r : ℕ) where
  width : ℕ
  L : Block a width
  W : Block b width
  ortho : Ortho W
  bound : width ≤ r

variable {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N} {z : Pair N r}

/-- Restrict both factors, retaining the original column order. -/
def restrict (h : OnPair u v z) : Factors a b r where
  width := z.l
  L := ((embed u)†).comp z.L
  W := ((embed v)†).comp z.W
  ortho := by
    intro x
    rw [← embed_ortho v,← comp_apply,reconstruct_rows v h.2,z.iso]
  bound := z.width

theorem recover_left (h : OnPair u v z) : (embed u).comp (restrict h).L = z.L :=
  reconstruct_rows u h.1

theorem recover_right (h : OnPair u v z) : (embed v).comp (restrict h).W = z.W :=
  reconstruct_rows v h.2

def entry (w : Factors a b r) (e : Fin a × Fin b) :=
  w.L ((w.W†) (EuclideanSpace.single e.2 1)) e.1

theorem dot (w : Factors a b r) (e : Fin a × Fin b) :
    entry w e = ∑ k, ((w.L†) (EuclideanSpace.single e.1 1)) k *
      ((w.W†) (EuclideanSpace.single e.2 1)) k := by
  have he (x : Row a) : x e.1 = ⟪EuclideanSpace.single e.1 (1:ℝ),x⟫ := by
    rw [EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [entry,he (w.L _),← adjoint_inner_left,PiLp.inner_apply]
  exact sum_congr rfl fun _ _ => by rw [RCLike.inner_apply,conj_trivial,mul_comm]

theorem entry_eq (h : OnPair u v z) (e : Fin a × Fin b) :
    entry (restrict h) e = z.L ((z.W†) (EuclideanSpace.single (v e.2) 1)) (u e.1) := by
  change (((embed u)†).comp z.L)
    (((((embed v)†).comp z.W)†) (EuclideanSpace.single e.2 1)) e.1 = _
  rw [adjoint_comp,adjoint_adjoint,comp_apply,comp_apply,embed_single,embed_adjoint]

theorem readout (h : OnPair u v z) (e : Fin a × Fin b) :
    entry (restrict h) e = cut u v z.state.X e := by
  rw [entry_eq]
  have he : action z.state.X = z.L.comp (z.W†) :=
    Comparison.action_entries (z.L.comp (z.W†))
  rw [← comp_apply,← he,action_col]
  rfl

def sparse (Ω : Finset (Fin a × Fin b)) (f : Fin a × Fin b → ℝ) : ArrayM a b :=
  WithLp.toLp 2 fun e => if e ∈ Ω then f e else 0

def err (w : Factors a b r) (M : ArrayM a b) (e : Fin a × Fin b) :=
  M e - entry w e

theorem residual_eq (h : OnPair u v z) (M : ArrayM a b) (Θ : Finset (Entry N)) :
    Pair.residual Θ (pad u v M) z =
      pad u v (sparse (RectLaw.mask (pair u v) Θ) (err (restrict h) M)) := by
  have he : action z.state.X = z.L.comp (z.W†) :=
    Comparison.action_entries (z.L.comp (z.W†))
  have hx (e : Entry N) : z.L ((z.W†) (EuclideanSpace.single e.2 1)) e.1 =
      pad u v (cut u v z.state.X) e := by
    rw [← comp_apply,← he,action_col,h.padding]
    rfl
  ext e
  change (if e ∈ Θ then pad u v M e - z.L ((z.W†) (EuclideanSpace.single e.2 1)) e.1 else 0) = _
  rw [hx]
  by_cases ha : e ∈ Set.range (pair u v)
  · obtain ⟨e,rfl⟩ := ha
    simp only [pad_apply,sparse,PiLp.toLp_apply,RectLaw.mem_mask,err,readout]
  · simp [pad_outside u v _ ha]

theorem sum_at {I : Type} (s : Finset I) (f : I → Row a) (i : Fin a) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, (f k) i := by
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
    inner_sum (𝕜 := ℝ) s f (EuclideanSpace.single i (1:ℝ))

theorem scatter (Ω : Finset (Fin a × Fin b)) (f : Fin a × Fin b → ℝ) (x : Row b) :
    rectAction (sparse Ω f) x =
      ∑ e ∈ Ω, (f e * x e.2) • EuclideanSpace.single e.1 (1:ℝ) := by
  have he : ∑ e ∈ Ω, (f e * x e.2) • EuclideanSpace.single e.1 (1:ℝ) =
      ∑ e, (sparse Ω f e * x e.2) • EuclideanSpace.single e.1 (1:ℝ) := by
    rw [← sum_subset (subset_univ Ω)
      (f := fun e => (sparse Ω f e * x e.2) • EuclideanSpace.single e.1 (1:ℝ))
      (fun i _ hi => by simp [sparse,hi])]
    exact sum_congr rfl fun e he => by simp [sparse,he]
  rw [he,Fintype.sum_prod_type]
  ext i
  rw [rectAction_apply,sum_at]
  symm
  rw [sum_eq_single i]
  · simp [sum_at,EuclideanSpace.single_apply]
  · intro j _ hj
    simp [sum_at,EuclideanSpace.single_apply,Ne.symm hj]
  · simp

theorem scatter_adjoint (Ω : Finset (Fin a × Fin b)) (f : Fin a × Fin b → ℝ) (x : Row a) :
    ((rectAction (sparse Ω f))†) x =
      ∑ e ∈ Ω, (f e * x e.1) • EuclideanSpace.single e.2 (1:ℝ) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,scatter,inner_sum,sum_inner]
  refine sum_congr rfl fun e _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right,conj_trivial,map_one]
  ring


/-- The corrected rectangular operator. -/
def input (Ω : Finset (Fin a × Fin b)) (p : ℝ) (M : ArrayM a b) (w : Factors a b r) :
    Block a b :=
  w.L.comp (w.W†) + (1/p : ℝ) • rectAction (sparse Ω (err w M))

/-- Corrected operator as a product using the two thin physical
factors and a single scatter. -/
theorem input_apply (Ω : Finset (Fin a × Fin b)) (p : ℝ) (M : ArrayM a b)
    (w : Factors a b r) (x : Row b) :
    input Ω p M w x = w.L ((w.W†) x) +
      ∑ e ∈ Ω, ((1/p * err w M e) * x e.2) • EuclideanSpace.single e.1 (1:ℝ) := by
  rw [input,add_apply,comp_apply,smul_apply,scatter,Finset.smul_sum]
  simp only [smul_smul,mul_assoc]

theorem input_adjoint (Ω : Finset (Fin a × Fin b)) (p : ℝ) (M : ArrayM a b)
    (w : Factors a b r) (x : Row a) :
    ((input Ω p M w)†) x = w.W ((w.L†) x) +
      ∑ e ∈ Ω, ((1/p * err w M e) * x e.1) • EuclideanSpace.single e.2 (1:ℝ) := by
  rw [input,map_add,map_smulₛₗ,conj_trivial,adjoint_comp,adjoint_adjoint,add_apply,
    comp_apply,smul_apply,scatter_adjoint,Finset.smul_sum]
  simp only [smul_smul,mul_assoc]

def lift (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b) :=
  (embed u).comp (T.comp ((embed v)†))

theorem input_eq (h : OnPair u v z) (M : ArrayM a b) (Θ : Finset (Entry N)) (p : ℝ) :
    Pair.input Θ p (pad u v M) z =
      lift u v (input (RectLaw.mask (pair u v) Θ) p M (restrict h)) := by
  have ht := congrArg (fun A : Block N z.l => A†) (recover_right h)
  simp only [adjoint_comp] at ht
  erw [Pair.input,residual_eq h,action_pad,input,lift,add_comp,smul_comp,comp_add,comp_smul,
    comp_assoc (restrict h).L,ht,← comp_assoc (embed u) (restrict h).L,recover_left h]

theorem lift_adjoint (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b) :
    (lift u v T)† = lift v u (T†) := by
  rw [lift,adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc,lift]

theorem lift_smul (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b) (s : ℝ) :
    s • lift u v T = lift u v (s • T) := by
  rw [lift,lift,smul_comp,comp_smul]

theorem lift_block (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b)
    (Z : Block N l) :
    (lift u v T).comp Z = (embed u).comp (T.comp (((embed v)†).comp Z)) := by
  rw [lift,comp_assoc,comp_assoc]

theorem lift_supported (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b)
    (Z : Block b l) :
    (lift u v T).comp ((embed v).comp Z) = (embed u).comp (T.comp Z) := by
  rw [lift_block,← comp_assoc ((embed v)†),(embed_ortho v).gram,id_comp]

/-- A rectangular power loop. Starting with Z, even the initial
multiplication is carried out in physical coordinates. -/
def powerLoop (T : Block a b) (Z : Block b l) : ℕ → Block a l
  | 0 => T.comp Z
  | k+1 => T.comp ((T†).comp (powerLoop T Z k))

theorem powerLoop_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b)
    (Z : Block N l) (k : ℕ) :
    (Runtime.powerLoop (lift u v T) Z k).1 =
      (embed u).comp (powerLoop T (((embed v)†).comp Z) k) := by
  induction k with
  | zero => exact lift_block u v T Z
  | succ k ih =>
    rw [Runtime.powerLoop,powerLoop]
    dsimp only
    rw [ih,lift_adjoint,lift_supported,lift_supported]

theorem powered_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b)
    (Z : Block N l) (c : ℕ) :
    powered (lift u v T) c Z =
      (embed u).comp (powerLoop T (((embed v)†).comp Z) (100*c)) := by
  simpa only [Runtime.sketch_count] using powerLoop_eq u v T Z (100*c)

theorem powerLoop_spec (T : Block a b) (Z : Block b l) (k : ℕ) :
    powerLoop T Z k = (Power.sketch T (T†) k).comp Z := by
  induction k with
  | zero => rw [powerLoop,Power.sketch_zero]
  | succ k ih =>
    rw [powerLoop,ih,Power.sketch_succ,comp_assoc,comp_assoc]

theorem sketch_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (T : Block a b)
    (Z : Block N l) (k : ℕ) :
    (Power.sketch (lift u v T) ((lift u v T)†) k).comp Z =
      (embed u).comp ((Power.sketch T (T†) k).comp (((embed v)†).comp Z)) := by
  simpa only [Runtime.powerLoop_spec,powerLoop_spec] using powerLoop_eq u v T Z k

end Fast.RectCost

