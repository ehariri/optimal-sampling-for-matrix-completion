import Fast.RectRecovery
import Fast.RectTrajectoryBase
import Fast.RectProbability
import Fast.RectRuntime

/-!
# One rectangular estimator for both observation laws
The squared-error and leverage conclusions are about physical matrices.
The padding dimension is used only to parameterize the precision and the
ambient mathematical representation of the thin factors.
-/
noncomputable section
namespace Fast.Rect
open Finset Recovery Gaussian MaskAverage MeasureTheory
open MatrixCompletion (CompactSVD Incoherent)
open scoped Classical

variable {a b r m : ℕ} {M : MatrixCompletion.Mat a b} {μ p : ℝ}

def left (a b : ℕ) := Fin.castLEEmb (le_max_left a b)
def right (a b : ℕ) := Fin.castLEEmb (le_max_right a b)

abbrev Phys (a b : ℕ) := Fin a × Fin b

def Large (a b r : ℕ) (p : ℝ) (E : Finset (Phys a b) → Set (Seed b r)) : Prop :=
  (∀ Ω, MeasurableSet (E Ω)) ∧
  (1 - 1/((max a b:ℕ):ℝ)^10 ≤
    MaskAverage.bernoulli p (fun Ω => (sequenceLaw b r).real (E Ω))) ∧
  ∀ m : ℕ, m ≤ a*b → p * (a*b:ℕ) = m →
    1 - 1/((max a b:ℕ):ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw b r).real (E Ω))

def charge (a b m r : ℕ) (p ε : ℝ) :=
  if p = 1 then 4*m else RectRuntime.operations a b m r ε

def storage (a b m r : ℕ) (p : ℝ) :=
  if p = 1 then 4*m else RectRuntime.words a b m r

def Costs (a b m r : ℕ) (p : ℝ) : Prop :=
  storage a b m r p ≤ 512*(m+max a b*r) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    (charge a b m r p ε : ℝ) ≤ 24002400 * ((m:ℝ)*r+max a b*(r:ℝ)^2) *
      Real.log (2*(max a b:ℕ)) * Real.log (2*r/ε)

theorem costs (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b) :
    Costs a b m r p := by
  constructor
  · unfold storage
    split
    · omega
    · exact RectRuntime.words_bound hr hra hrb
  intro ε he he'
  unfold charge
  split
  · exact RectRuntime.copy_bound hn hr he he'
  · exact RectRuntime.operations_bound hn hr hra hrb he he'

theorem card_phys (a b : ℕ) : Fintype.card (Phys a b) = a*b := by simp [Phys]

variable [NeZero (max a b)]

/-- The rectangular inputs are the observed entries, mask, sampling
fraction, rank and stream of b-by-r standard Gaussian blocks. -/
def estimate (r : ℕ) (p : ℝ) (Ω : Finset (Phys a b)) (B : ArrayM a b)
    (y : Seed b r) : ℕ → ArrayM a b :=
  if p = 1 then fun _ => observed Ω B
  else if h : Optimal.Ready (max a b) r then
    RectTrajectory.output (left a b) (right a b) p h Ω B (RectTrajectory.rounded (max a b) y)
  else fun _ => 0

theorem observations (p : ℝ) {Ω : Finset (Phys a b)} {B B' : ArrayM a b}
    (hb : ∀ e ∈ Ω, B e = B' e) (y : Seed b r) :
    estimate r p Ω B y = estimate r p Ω B' y := by
  have e : observed Ω B = observed Ω B' := by
    ext i
    by_cases hi : i ∈ Ω <;> simp [observed,hi,show i ∈ Ω → B i = B' i from hb i]
  unfold estimate
  split_ifs with h₁ h₂
  · rw [e]
  · rw [← RectTrajectory.observations _ _ _ _ Ω B,
      ← RectTrajectory.observations _ _ _ _ Ω B', e]
  · rfl

def Success (S : CompactSVD M r) (μ p : ℝ) : Prop :=
  ∃ E : Finset (Phys a b) → Set (Seed b r), Large a b r p E ∧
    ∀ Ω y, y ∈ E Ω → (Ω.card : ℝ) ≤ 2*p*(a*b:ℕ) ∧ Costs a b Ω.card r p ∧
      ∀ B : ArrayM a b, (∀ x ∈ Ω, B x = vec M x) →
        Recovers S μ (estimate r p Ω B y)

theorem full {S : CompactSVD M r} (hn : 2 ≤ max a b) (hr : 1 ≤ r)
    (hμ : 1 ≤ μ) (inc : Incoherent S μ) : Success S μ 1 := by
  let E := fun Ω : Finset (Phys a b) =>
    if Ω = univ then (Set.univ : Set (Seed b r)) else ∅
  have prob : (sequenceLaw b r).real (E univ) = 1 := by
    rw [show E univ = Set.univ by simp [E], measureReal_univ_eq_one]
  have goal : 1 - 1/((max a b:ℕ):ℝ)^10 ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨E,⟨?_,?_,?_⟩,?_⟩
  · intro Ω
    unfold E
    split <;> simp
  · rw [MaskAverage.bernoulli, sum_eq_single (univ : Finset (Phys a b))]
    · simp [MaskAverage.weight,prob]
    · intro Ω _ hΩ
      simp [E,hΩ]
    · simp
  · intro m hm hmean
    have he : m = a*b := by
      rw [one_mul] at hmean
      exact_mod_cast hmean.symm
    subst m
    refine goal.trans (le_of_eq ?_)
    rw [← fixed_one (I := Phys a b) (m := a*b) (card_phys a b).ge, fixed, fixed]
    apply congrArg (fun x : ℝ => x / _)
    apply sum_congr rfl
    intro Ω hΩ
    have hΩ' : Ω = univ := Finset.eq_univ_of_card Ω
      ((mem_powersetCard.mp hΩ).2.trans (card_phys a b).symm)
    rw [hΩ',prob]
  intro Ω y hy
  have hΩ : Ω = univ := by by_contra h; simp [E,h] at hy
  subst Ω
  refine ⟨?_,costs hn hr (frame_rank S.U S.orthU) (frame_rank S.V S.orthV),?_⟩
  · rw [card_univ,card_phys]
    linarith only [Nat.cast_nonneg (α := ℝ) (a*b)]
  intro B hb
  have he : observed univ B = vec M := by ext i; simp [observed,hb i (mem_univ _)]
  rw [estimate,if_pos rfl,he]
  exact exact_result hr hμ inc

end Fast.Rect
