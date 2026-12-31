import Fast.RectBase
import Fast.Trajectory

/-!
# Coordinate support for virtual square operators

Both stored factors vanish identically off the designated rows.
The ambient space is a convenient common domain for the linear maps.
Changing the mask outside the physical rectangle cannot change the
correction on a supported pair.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.RectTrajectory

variable {N a b q r l : ℕ}

/-- Standard initial coordinate segments, when the inclusions are the prefix maps. -/
def PhysicalRows (m : ℕ) (A : Block N q) : Prop :=
  ∀ x (i : Fin N), m ≤ i.val → A x i = 0

def Physical (m n : ℕ) (Y : Sq N) : Prop :=
  PhysicalRows m Y ∧ PhysicalRows n (Y†)

def PairPhysical (m n : ℕ) (z : Pair N r) : Prop :=
  PhysicalRows m z.L ∧ PhysicalRows n z.W

/-- The physical coordinate sets can be arbitrary. -/
def OnRows (u : Fin a ↪ Fin N) (A : Block N q) : Prop :=
  ∀ x (i : Fin N), i ∉ Set.range u → A x i = 0

def OnMatrix (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (Y : Sq N) : Prop :=
  OnRows u Y ∧ OnRows v (Y†)

def OnPair (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (z : Pair N r) : Prop :=
  OnRows u z.L ∧ OnRows v z.W

variable {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N} {A : Block N q}
    {z : Pair N r} {Y : Sq N}

theorem OnRows.physical (h : OnRows u A) (hu : ∀ i, (u i).val < a) :
    PhysicalRows a A := fun x i hi => h x i (by
  rintro ⟨j,rfl⟩
  exact (hu j).not_ge hi)

theorem OnMatrix.physical (h : OnMatrix u v Y)
    (hu : ∀ i, (u i).val < a) (hv : ∀ i, (v i).val < b) :
    Physical a b Y := ⟨h.1.physical hu, h.2.physical hv⟩

theorem OnPair.physical (h : OnPair u v z)
    (hu : ∀ i, (u i).val < a) (hv : ∀ i, (v i).val < b) :
    PairPhysical a b z := ⟨h.1.physical hu, h.2.physical hv⟩

theorem OnRows.comp (h : OnRows u A) (B : Block q l) : OnRows u (A.comp B) :=
  fun x i hi => h (B x) i hi

theorem OnRows.smul (h : OnRows u A) (t : ℝ) : OnRows u (t • A) := by
  intro x i hi
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, h x i hi, mul_zero]

theorem OnMatrix.smul (h : OnMatrix u v Y) (t : ℝ) : OnMatrix u v (t • Y) := by
  refine ⟨h.1.smul _, ?_⟩
  rw [map_smulₛₗ, conj_trivial]
  exact h.2.smul _

theorem OnPair.zero (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) :
    OnPair u v (Pair.zero N r) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem OnPair.matrix (h : OnPair u v z) : OnMatrix u v (action z.state.X) := by
  change OnMatrix u v (action (Comparison.entries (z.L.comp (z.W†))))
  rw [Comparison.action_entries]
  refine ⟨h.1.comp _,?_⟩
  rw [adjoint_comp,adjoint_adjoint]
  exact h.2.comp _

theorem OnPair.padding (h : OnPair u v z) : pad u v (cut u v z.state.X) = z.state.X := by
  ext e
  by_cases he : e ∈ Set.range (pair u v)
  · obtain ⟨f,rfl⟩ := he
    exact pad_apply u v _ f
  rw [pad_outside u v _ he]
  by_cases hi : e.1 ∈ Set.range u
  · have hj : e.2 ∉ Set.range v := by
      obtain ⟨i,hi⟩ := hi
      rintro ⟨j,hj⟩
      exact he ⟨(i,j),Prod.ext hi hj⟩
    have hh := h.matrix.2 (EuclideanSpace.single e.1 1) e.2 hj
    rw [action_row] at hh
    exact hh.symm
  · have hh := h.matrix.1 (EuclideanSpace.single e.2 1) e.1 hi
    rw [action_col] at hh
    exact hh.symm

theorem OnPair.mask_eq (h : OnPair u v z) {Ω Ω' : Finset (Entry N)}
    (hΩ : RectLaw.mask (pair u v) Ω = RectLaw.mask (pair u v) Ω') :
    observe Ω z.state.X = observe Ω' z.state.X := by
  rw [← h.padding, observe_pad, observe_pad, hΩ]

theorem OnPair.input_eq (h : OnPair u v z) (p : ℝ) {Ω Ω' : Finset (Entry N)}
    (hΩ : RectLaw.mask (pair u v) Ω = RectLaw.mask (pair u v) Ω')
    {B B' : Mat N} (hb : observe Ω B = observe Ω' B') :
    Pair.input Ω p B z = Pair.input Ω' p B' z := by
  rw [Pair.input_eq, Pair.input_eq, corrected_eq, corrected_eq, hb,
    correction, correction, h.mask_eq hΩ]

end Fast.RectTrajectory
