import Fast.NumericsProcedure
import Fast.ComparisonCanonical

/-!
# Observation-only data for a step of the algorithm

The current state represents its estimate as two factors of width at
most r. The product is queried only on the observed entries. Multiplying
the corrected operator uses these factors and one sparse residual.
These identities hold even on a failed width test or a bad random draw.
-/

open Fast.Recovery Fast.Numerics Fast.Transport ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.Trajectory

variable {n r : ℕ}

theorem observed_twice (Ω : Finset (Entry n)) (B : Mat n) :
    observe Ω (observe Ω B) = observe Ω B := by
  ext e
  by_cases h : e ∈ Ω <;> simp [observe,h]

theorem observed_equal (Ω : Finset (Entry n)) {B B' : Mat n}
    (h : ∀ e ∈ Ω, B e = B' e) : observe Ω B = observe Ω B' := by
  ext e
  by_cases he : e ∈ Ω
  · simp [observe,he,h e he]
  · simp [observe,he]

/-- The other factor corresponding to the stored right frame. -/
def leftFactor (s : State n r) : Block n s.l := (action s.X).comp s.W

theorem factors (s : State n r) : (leftFactor s).comp (s.W†) = action s.X := by
  have he := s.support
  rw [off,comp_sub,comp_id,onto,← comp_assoc,sub_eq_zero] at he
  exact he.symm

theorem rank_bound (s : State n r) : rank s.X ≤ r := by
  have hl : rowSpace s.X ≤ LinearMap.range s.W.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change fiber (rows n) s.X i ∈ _
    rw [← action_row, ← factors s, adjoint_comp, adjoint_adjoint, comp_apply]
    exact LinearMap.mem_range_self _ _
  apply (Submodule.finrank_mono hl).trans
  apply s.W.toLinearMap.finrank_range_le.trans
  simpa [Row, Vec] using s.width

def entry (s : State n r) (e : Entry n) : ℝ :=
  leftFactor s ((s.W†) (EuclideanSpace.single e.2 1)) e.1

theorem entry_eq (s : State n r) (e : Entry n) : entry s e = s.X e := by
  rw [entry, ← comp_apply, factors, action_col]
  rfl

/-- The support of this residual is a subset of the single mask. -/
def sparse (Ω : Finset (Entry n)) (B : Mat n) (s : State n r) : Mat n :=
  WithLp.toLp 2 fun e => if e ∈ Ω then B e - entry s e else 0

theorem sparse_outside (Ω : Finset (Entry n)) (B : Mat n) (s : State n r)
    {e : Entry n} (he : e ∉ Ω) : sparse Ω B s e = 0 := if_neg he

theorem sparse_eq (Ω : Finset (Entry n)) (B : Mat n) (s : State n r) :
    sparse Ω B s = observe Ω B - observe Ω s.X := by
  ext e
  by_cases he : e ∈ Ω <;> simp [sparse,observe,he,entry_eq]

/-- Low-rank plus sparse representation of the corrected input. -/
def corrected (Ω : Finset (Entry n)) (p : ℝ) (B : Mat n) (s : State n r) : Sq n :=
  (leftFactor s).comp (s.W†) + (1/p : ℝ) • action (sparse Ω B s)

theorem corrected_eq (Ω : Finset (Entry n)) (p : ℝ) (B : Mat n) (s : State n r) :
    corrected Ω p B s = action (correction Ω p (observe Ω B) s.X) := by
  have ha (X Z : Mat n) : action (X+Z) = action X + action Z := by
    rw [← sub_eq_iff_eq_add,← action_sub,add_sub_cancel_right]
  rw [corrected, factors, sparse_eq, correction, ha, Comparison.Canonical.scale_action]

theorem corrected_data (d : Run n) (k : ℕ) (s : State n r) (hs : d.X k = s.X) :
    corrected d.Ω d.p d.data s = action (d.input k) := by
  rw [corrected_eq, Run.input, hs, Run.data, observed_twice]

end Fast.Trajectory
