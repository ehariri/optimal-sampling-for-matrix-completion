import Fast.CoeffCost
import Fast.Coefficients

/-!
# From tests of individual shapes to simultaneous comparison coefficients

The fixed-shape hypotheses below avoid any presupposition that a
coefficient is a sum over shapes. We derive this identity from the
initial condition and the retained recurrence. The frame tests act
on ordered products and may themselves read the mask.
-/

open Finset Fast.Recovery Fast.Comparison Fast.Isometry Fast.Numerics Fast.Windows
open scoped Classical
noncomputable section
namespace Fast.Coefficients

variable {n r K : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {p μ α C B θ η : ℝ}

def sideShape (b : Entry n ≃ Entry n) (w : Entry n → ℝ) (m : ℝ)
    (v : Shape → Sq (2*n)) (W : Numerics.Block (2*n) (2*r)) (P : Numerics.Block n (2*n))
    (j : ℕ) (z : FrameIndex n) (s : Shape) : ℝ :=
  match z with
  | .inl _ => ‖Shape.test (productTest P W j) v s‖
  | .inr (.inl i) =>
    ‖Shape.test (productTest ((Transport.weight (fun t => w (b (i,t)))).comp P) W j) v s‖
  | .inr (.inr i) =>
    ‖Shape.test (productTest ((1/m:ℝ) • ((coord i).comp P)) W j) v s‖

def frameShape (S : MatrixCompletion.CompactSVD M r) (w : Entry n → ℝ) (m : ℝ)
    (v : Shape → Sq (2*n)) (j : ℕ) (left : Bool) (z : FrameIndex n) (s : Shape) : ℝ :=
  if left then sideShape (cols n) w m v (block S.U S.V) (first n) j z s
  else sideShape (rows n) w m v (block S.U S.V) (second n) j z s

theorem frame_sum {R : Recurrence (Sq (2*n))} {X : ℕ → Fin K → Sq (2*n)}
    (h : R.Valid X) (w : Entry n → ℝ) (m : ℝ) (k j : ℕ) {d : ℕ} (hd : d ≤ K)
    (left : Bool) (z : FrameIndex n) :
    |frameValue S w m (X k) j d left z| ≤
      ∑ s ∈ Shape.forests j d, |frameShape S w m (R.eval k) j left z s| := by
  rcases z with _ | _ | _ <;> cases left <;>
    simp only [frameValue, sideValue, frameShape, sideShape, Bool.false_eq_true, if_true,
      if_false, abs_norm, h.frame k _ hd] <;>
    exact norm_sum_le _ _

abbrev Updates (n : ℕ) := Finset (Entry n) → ℝ → Recurrence (Sq (2*n))

/-- Only single shapes occur in these moment and representation inputs. -/
structure FixedInputs (S : MatrixCompletion.CompactSVD M r) (μ p α C B θ : ℝ)
    (X : Family n K) (R : Updates n) : Prop where
  valid : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ Ω, (R Ω a).Valid (X Ω a)
  tree : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ s : Shape,
    s.roots = 1 → s.degree ≤ K →
    Term p α C B θ n (order K s.degree) (order K s.degree) s
      (fun Ω => ‖(R Ω a).eval k s‖)
  frame : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ s : Shape,
    0 < s.roots → s.degree ≤ K → ∀ left z,
    Term p α C B θ n (order K s.degree) 1 s (fun Ω =>
      frameShape S (weights Ω p) (Real.sqrt (μ*r/n)) ((R Ω a).eval k) s.roots left z s)

variable {X : Family n K} {R : Updates n}

theorem FixedInputs.inputs (h : FixedInputs S μ p α C B θ X R) :
    Inputs S μ p α C B θ X := by
  constructor
  · intro a k ha i
    refine ⟨Shape.forests 1 (i.val+1), fun s Ω => ‖(R Ω a).eval k s‖,
      fun _ hs => (Shape.mem_forests.mp hs).1,?_,?_⟩
    · intro s hs
      obtain ⟨hd,hr⟩ := Shape.mem_forests.mp hs
      have ht := h.tree a k ha s hr (hd.le.trans i.isLt)
      rw [hd] at ht
      exact ht
    · intro Ω
      simp only [abs_norm, (h.valid a k ha Ω).tree k i]
      exact norm_sum_le _ _
  · intro a k ha d j hj _ hd left z
    refine ⟨Shape.forests j d,
      fun s Ω => frameShape S (weights Ω p) (Real.sqrt (μ*r/n)) ((R Ω a).eval k) j left z s,
      fun _ hs => (Shape.mem_forests.mp hs).1,?_,?_⟩
    · intro s hs
      obtain ⟨he,hr⟩ := Shape.mem_forests.mp hs
      have ht := h.frame a k ha s (hj.trans_eq hr.symm) (he.le.trans hd) left z
      rw [he,hr] at ht
      exact ht
    · intro Ω
      exact frame_sum (h.valid a k ha Ω) _ _ k j hd left z

theorem FixedInputs.listed (h : FixedInputs S μ p α C B θ X R) (hr : Rates p α C B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η) :
    MaskAverage.probability p (fun Ω => ¬ Listed S μ p η X Ω) ≤ 1/(n:ℝ)^20 :=
  h.inputs.listed hr hn hrank hK hK' hη hs

theorem FixedInputs.selected [NeZero n]
    (h : FixedInputs S μ p α C B θ X R) (hr : Rates p α C B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η) :
    MaskAverage.probability p (fun Ω => ¬ Selected S μ p η X Ω) ≤ 1/(n:ℝ)^20 :=
  h.inputs.selected hr hn hrank hK hK' hη hs

end Fast.Coefficients
