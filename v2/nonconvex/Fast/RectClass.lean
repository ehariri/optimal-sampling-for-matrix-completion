import Fast.RectMinimaxRate

/-!
# Minimax success for arbitrary positive spectra

The same rates apply to every intermediate class between the unit
singular value subclass and the full class, with a common constant.
-/
noncomputable section
namespace Fast.RectMinimax
open MatrixCompletion MatrixCompletion.Minimax LowerBound Rect
open scoped Classical
attribute [local instance] LowerBound.rectMatSpace LowerBound.rectMatSingleton
variable {a b r : ℕ} {μ : ℝ}

def Admissible (r : ℕ) (μ : ℝ) (X : Mat a b) : Prop :=
  ∃ S : CompactSVD X r, Incoherent S μ

theorem unit_subset (X : Mat a b) (h : Target r μ X) : Admissible r μ X := by
  obtain ⟨_,S,hS,_⟩ := h
  exact ⟨S,hS⟩

def optimalSuccess (d : Design a b) (P : Mat a b → Prop) : ℝ :=
  ⨆ A : Decoder a b, ⨅ X : {X : Mat a b // P X}, d.law.avg (success A X.val)

theorem class_order :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) (μ : ℝ) (d : Design a b) (P : Mat a b → Prop),
      16 ≤ max a b → 1 ≤ r → r ≤ a → r ≤ b → 1 ≤ μ →
      (∀ X, Target r μ X → P X) → (∀ X, P X → Admissible r μ X) →
      (d.spend ≤ budget a b r μ → optimalSuccess d P ≤ bound (max a b)) ∧
      (Enough d r μ D → 1 - 1/((max a b:ℕ):ℝ)^10 ≤ optimalSuccess d P) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨Constants.sample C, by linarith only [Constants.sample_ge C,Constants.threshold_ge C],?_⟩
  intro a b r μ d P hn hr hra hrb hμ lo hi
  haveI : NeZero (max a b) := ⟨by omega⟩
  obtain ⟨Z,hZ⟩ := target_nonempty hr hra hrb hμ
  haveI : Nonempty {X : Mat a b // P X} := ⟨⟨Z,lo Z hZ⟩⟩
  unfold optimalSuccess
  constructor
  · intro hb
    refine Real.iSup_le (fun A => ?_) (by unfold bound; positivity)
    obtain ⟨X,hX,h⟩ := lower_bound d hn hr hra hrb hμ hb A
    refine (ciInf_le ?_ (⟨X,lo X hX⟩ : {X : Mat a b // P X})).trans h
    refine ⟨0,?_⟩
    rintro _ ⟨Y,rfl⟩
    exact success_nonneg d A Y.val
  intro h
  have hp := rate_le_one d (hr.trans hra) (hr.trans hrb)
  have hs := (enough_iff d (hr.trans hra) (hr.trans hrb)).mp h
  refine le_trans ?_ (le_ciSup ?_ (decoder r (rate d)))
  · apply le_ciInf
    rintro ⟨X,hX⟩
    obtain ⟨S,hS⟩ := hi X hX
    exact decoder_success d (at_rate U (by omega) hr hμ hS hp hs)
  · refine ⟨1, ?_⟩
    rintro _ ⟨A,rfl⟩
    refine (ciInf_le ?_ (⟨Z,lo Z hZ⟩ : {X : Mat a b // P X})).trans (success_le_one d A Z)
    refine ⟨0, ?_⟩
    rintro _ ⟨X,rfl⟩
    exact success_nonneg d A X.val

theorem full_class :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) (μ : ℝ) (d : Design a b),
      16 ≤ max a b → 1 ≤ r → r ≤ a → r ≤ b → 1 ≤ μ →
      (d.spend ≤ budget a b r μ →
        optimalSuccess d (Admissible r μ) ≤ bound (max a b)) ∧
      (Enough d r μ D →
        1 - 1/((max a b:ℕ):ℝ)^10 ≤ optimalSuccess d (Admissible r μ)) := by
  obtain ⟨D,hD,h⟩ := class_order
  exact ⟨D,hD,fun a b r μ d hn hr ha hb hμ =>
    h a b r μ d _ hn hr ha hb hμ unit_subset (fun _ => id)⟩

end Fast.RectMinimax
