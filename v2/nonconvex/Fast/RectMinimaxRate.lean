import Fast.RectExecution
import Fast.RectMinimax

/-!
# Matching upper and lower bounds in the same statistical experiment

The sufficient and insufficient budgets are in physical entries.
The upper result is for the full incoherent class. Both inequalities
on minimax success already hold on the unit singular value subclass.
-/
noncomputable section
namespace Fast.RectMinimax
open MatrixCompletion LowerBound Rect
variable {a b r : ℕ} {D μ : ℝ}

def Enough (d : Design a b) (r : ℕ) (μ D : ℝ) : Prop :=
  min ((a*b:ℕ):ℝ) (D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ))) ≤ d.spend

theorem enough_iff (d : Design a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Enough d r μ D ↔
      min 1 (D * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ)) ≤ rate d := by
  have hs : (0:ℝ) < (min a b:ℕ) := by exact_mod_cast lt_min ha hb
  have hL : (0:ℝ) < (a*b:ℕ) := by positivity
  rw [Enough,spend_eq]
  conv_rhs => rw [← mul_le_mul_iff_left₀ hL, min_mul_of_nonneg _ _ hL.le,one_mul]
  have eq : D * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ) * (a*b:ℕ) =
      D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ)) := by
    rw [Rect.product,Nat.cast_mul]
    field_simp
  rw [eq]

theorem rate_le_one (d : Design a b) (ha : 1 ≤ a) (hb : 1 ≤ b) : rate d ≤ 1 := by
  cases d with
  | bernoulli _ _ hp => exact hp
  | fixed _ hk => exact fraction_le ha hb hk

theorem minimax_order :
    ∃ D : ℝ, 2 ≤ D ∧
      ∀ (a b r : ℕ) (μ : ℝ) (d : Design a b),
      16 ≤ max a b → 1 ≤ r → r ≤ a → r ≤ b → 1 ≤ μ →
      (d.spend ≤ budget a b r μ → minimax d r μ ≤ bound (max a b)) ∧
      (Enough d r μ D →
        (∀ (M : Mat a b) (S : CompactSVD M r), Incoherent S μ → Physical S μ (rate d)) ∧
        1 - 1/((max a b:ℕ):ℝ)^10 ≤ minimax d r μ) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨Constants.sample C, by linarith only [Constants.sample_ge C,Constants.threshold_ge C],?_⟩
  intro a b r μ d hn hr hra hrb hμ
  refine ⟨minimax_bound d hn hr hra hrb hμ,?_⟩
  intro h
  haveI : NeZero (max a b) := ⟨by omega⟩
  have hn' : 2 ≤ max a b := by omega
  have hp := rate_le_one d (hr.trans hra) (hr.trans hrb)
  have hs := (enough_iff d (hr.trans hra) (hr.trans hrb)).mp h
  exact ⟨fun _ _ inc => physical_at_rate U hn' hr hμ inc hp hs,
    upper d hr hra hrb hμ fun _ _ inc => at_rate U hn' hr hμ inc hp hs⟩

end Fast.RectMinimax
