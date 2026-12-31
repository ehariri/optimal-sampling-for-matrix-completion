import Fast.CoeffTail
import Fast.WindowsCases

/-!
# Uniform coefficients of the same-mask comparison process

The input is a deterministic expansion for each retained coefficient
on the finite list. Each expansion supplies the raw moments of its
unweighted terms, as specified in Fast.CoeffMoment. The event below
uses precisely the doubled frame, weighted and coordinate tests of
Fast.Comparison.Coefficients. A deterministic window argument then
extends the event to all stages at the observed initial scale.
-/

open Finset Fast.Recovery Fast.Comparison Fast.Isometry Fast.Numerics Fast.Windows
open scoped Classical
noncomputable section
namespace Fast.Coefficients

variable {n r K : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {p μ α C B θ η : ℝ}

/-- Coefficients indexed by mask, initial scale, stage and degree minus one. -/
abbrev Family (n K : ℕ) := Finset (Entry n) → ℝ → ℕ → Fin K → Sq (2*n)

abbrev FrameIndex (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n

def sideValue (b : Entry n ≃ Entry n) (w : Entry n → ℝ) (m : ℝ)
    (X : Fin K → Sq (2*n)) (W : Numerics.Block (2*n) (2*r)) (P : Numerics.Block n (2*n))
    (j d : ℕ) : FrameIndex n → ℝ
  | .inl _ => ‖coefficient (productTest P W j) X d‖
  | .inr (.inl i) =>
    ‖coefficient (productTest ((Transport.weight (fun t => w (b (i,t)))).comp P) W j) X d‖
  | .inr (.inr i) =>
    ‖coefficient (productTest ((1/m:ℝ) • ((coord i).comp P)) W j) X d‖

def frameValue (S : MatrixCompletion.CompactSVD M r) (w : Entry n → ℝ) (m : ℝ)
    (X : Fin K → Sq (2*n)) (j d : ℕ) (left : Bool) (z : FrameIndex n) : ℝ :=
  if left then sideValue (cols n) w m X (block S.U S.V) (first n) j d z
  else sideValue (rows n) w m X (block S.U S.V) (second n) j d z

theorem frame_zero (w : Entry n → ℝ) (m : ℝ) (X : Fin K → Sq (2*n))
    {d j : ℕ} (hd : d < j) (left : Bool) (z : FrameIndex n) :
    frameValue S w m X j d left z = 0 := by
  rcases z with _ | _ | _ <;> cases left <;>
    simp [frameValue, sideValue, coefficient_zero hd]

/-- The analytic and raw moment inputs are required only for positive powers
up to the retained degree. The weights are functions of the actual mask. -/
structure Inputs (S : MatrixCompletion.CompactSVD M r) (μ p α C B θ : ℝ)
    (X : Family n K) : Prop where
  tree : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ i : Fin K,
    Expansion p α C B θ n (order K (i.val+1)) (order K (i.val+1)) (i.val+1)
      (fun Ω => ‖X Ω a k i‖)
  frame : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ d j, 0 < j → j ≤ d → d ≤ K →
    ∀ left z, Expansion p α C B θ n (order K d) 1 d (fun Ω =>
      frameValue S (weights Ω p) (Real.sqrt (μ*r/n)) (X Ω a k) j d left z)

def value (S : MatrixCompletion.CompactSVD M r) (w : Entry n → ℝ) (m : ℝ)
    (X : Fin K → Sq (2*n)) : Channel n K → ℝ
  | (i,.inl _) => ‖X i‖
  | (i,.inr (j,left,z)) => frameValue S w m X (j.val+1) (i.val+1) left z

def saving : Channel n K → ℕ
  | (i,.inl _) => order K (i.val+1)
  | (_,.inr _) => 1

theorem saving_pos (z : Channel n K) : 0 < saving z := by
  rcases z with ⟨i,_|_⟩
  · exact order_pos (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos _)
  · exact Nat.one_pos

variable {X : Family n K}

theorem Inputs.channel (h : Inputs S μ p α C B θ X)
    {a : ℝ} {k : ℕ} (ha : (a,k) ∈ casesList (vector M) S.σ K)
    (z : Channel n K) : Expansion p α C B θ n (order K (z.1.val+1)) (saving z) (z.1.val+1)
      (fun Ω => value S (weights Ω p) (Real.sqrt (μ*r/n)) (X Ω a k) z) := by
  rcases z with ⟨i,_|⟨j,left,z⟩⟩
  · exact h.tree a k ha i
  · rcases le_or_gt (j.val+1) (i.val+1) with hj | hj
    · exact h.frame a k ha _ _ (Nat.succ_pos _) hj i.isLt left z
    · refine ⟨∅,0,by simp,by simp,fun Ω => ?_⟩
      simp [value, frame_zero _ _ _ hj]

theorem of_sideValues {b : Entry n ≃ Entry n} {w : Entry n → ℝ} {m : ℝ}
    {A : Fin K → Sq (2*n)} {W : Numerics.Block (2*n) (2*r)}
    {P : Numerics.Block n (2*n)}
    (h : ∀ i j : Fin K, ∀ z, sideValue b w m A W P (j.val+1) (i.val+1) z ≤ η^(i.val+1)) :
    Tests b w m η A W P := by
  have h' (j : ℕ) (hj : 1 ≤ j) (d : ℕ) (hd : j ≤ d) (hK : d ≤ K) (z) :
      sideValue b w m A W P j d z ≤ η^d := by
    obtain _ | j := j
    · omega
    obtain _ | d := d
    · omega
    exact h ⟨d,by omega⟩ ⟨j,by omega⟩ z
  exact ⟨fun j hj d hd hk => h' j hj d hd hk (.inl ()),
    fun i j hj d hd hk => h' j hj d hd hk (.inr (.inl i)),
    fun i j hj d hd hk => h' j hj d hd hk (.inr (.inr i))⟩

theorem of_channels {w : Entry n → ℝ} {m : ℝ} {A : Fin K → Sq (2*n)}
    (h : ∀ z : Channel n K, |value S w m A z| ≤ η^(z.1.val+1) / Gain.root (saving z)) :
    Comparison.Coefficients S w m η A := by
  have h' (z) := (le_abs_self _).trans (h z)
  have hf (i j : Fin K) (left : Bool) (z : FrameIndex n) :
      frameValue S w m A (j.val+1) (i.val+1) left z ≤ η^(i.val+1) := by
    simpa [value, saving, Gain.root] using h' (i,.inr (j,left,z))
  exact ⟨fun i => h' (i,.inl ()), of_sideValues (fun i j => hf i j true),
    of_sideValues (fun i j => hf i j false)⟩

/-- The single-mask coefficient event before the data-dependent selection. -/
def Listed (S : MatrixCompletion.CompactSVD M r) (μ p η : ℝ) (X : Family n K)
    (Ω : Finset (Entry n)) : Prop :=
  ∀ a k, (a,k) ∈ casesList (vector M) S.σ K →
    Comparison.Coefficients S (weights Ω p) (Real.sqrt (μ*r/n)) η (X Ω a k)

/-- Transfer the estimate to any deterministic consequence of the list event.
The failure probability is over the product law of the one observation mask. -/
theorem Inputs.transfer (h : Inputs S μ p α C B θ X) (hr : Rates p α C B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η)
    {good : Finset (Entry n) → Prop} (ht : ∀ Ω, Listed S μ p η X Ω → good Ω) :
    MaskAverage.probability p (fun Ω => ¬ good Ω) ≤ 1/(n:ℝ)^20 := by
  refine simultaneous hr (by omega) hK hη hs (allCases (vector M) S.σ K)
    (allCases_card _ _ hn hrank hK') (fun z => z.2.1.val+1) (fun z => saving z.2)
    (fun z Ω => value S (weights Ω p) (Real.sqrt (μ*r/n)) (X Ω z.1.1 z.1.2) z.2)
    (fun z _ => ⟨Nat.succ_pos _,z.2.1.isLt,saving_pos z.2⟩) ?_ ?_
  · intro z hz
    exact h.channel (mem_product.mp hz).1 z.2
  · intro Ω hall
    apply ht Ω
    intro a k hak
    exact of_channels fun z => hall ((a,k),z) (mem_product.mpr ⟨hak,mem_univ _⟩)

theorem Inputs.listed (h : Inputs S μ p α C B θ X) (hr : Rates p α C B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η) :
    MaskAverage.probability p (fun Ω => ¬ Listed S μ p η X Ω) ≤ 1/(n:ℝ)^20 :=
  h.transfer hr hn hrank hK hK' hη hs fun _ hΩ => hΩ

section Selected

variable [NeZero n]

/-- The history, spectral subspace and test maps may all use the observed
mask. No extra probability is charged for stages after the finite list. -/
def Selected (S : MatrixCompletion.CompactSVD M r) (μ p η : ℝ)
    (X : Family n K) (Ω : Finset (Entry n)) : Prop :=
  let a := initial p (observe Ω (vector M))
  ∀ δ, Geometry S μ p δ Ω →
    ∀ Q D T, History S.σ a (X Ω a) Q D T →
      ∀ k, Comparison.Coefficients S (weights Ω p) (Real.sqrt (μ*r/n)) η (X Ω a k)

theorem Listed.selected {Ω : Finset (Entry n)} (h : Listed S μ p η X Ω) (hη : 0 ≤ η) :
    Selected S μ p η X Ω := by
  intro δ g Q D T hh k
  exact observed_coefficients g hη (X Ω) hh h k

theorem Inputs.selected (h : Inputs S μ p α C B θ X) (hr : Rates p α C B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η) :
    MaskAverage.probability p (fun Ω => ¬ Selected S μ p η X Ω) ≤ 1/(n:ℝ)^20 :=
  h.transfer hr hn hrank hK hK' hη hs fun _ hΩ => hΩ.selected hη.le

end Selected

end Fast.Coefficients
