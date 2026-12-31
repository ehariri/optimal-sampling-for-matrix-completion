import Fast.WindowsTime
import Fast.Comparison

/-!
# Finite memory of the comparison polynomial

We use the actual degree indexing and multilinear composition from
Fast.ComparisonSeries. In physical units each update has one fixed
linear mask and a Taylor polynomial. Only the agreement of the
physical Taylor expansion on clean stages is an analytic hypothesis.
The coefficient identities across all matching histories follow here
by induction on the length of the history.
-/

open Finset Fast.Comparison
open scoped Classical
noncomputable section

namespace Fast.Windows

variable {r K q d k l : ℕ} {a η : ℝ} {σ : Fin r → ℝ}
variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Converting back to physical units, both in the input and output. -/
def jet (a : ℝ) (Q : ∀ q : ℕ, A[×q]→L[ℝ] A) (q : ℕ) :
    A[×q]→L[ℝ] A := (a * (a^q)⁻¹) • Q q

theorem coefficient_scale (f : A[×q]→L[ℝ] Y) (C : Fin K → A) (a : ℝ) (d : ℕ) :
    coefficient f (a • C) d = a^q • coefficient f C d := by
  rw [coefficient, coefficient, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simpa only [prod_const, card_univ, Fintype.card_fin, Pi.smul_apply] using
    f.map_smul_univ (fun _ => a) (fun i => C (v i))

theorem composed_scale (ha : 0 < a) (Q : ∀ q : ℕ, A[×q]→L[ℝ] A)
    (C : Fin K → A) (d : ℕ) :
    composed (jet a Q) (a • C) d = a • composed Q C d := by
  rw [composed, composed, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [coefficient_scale]
  have h : coefficient (jet a Q q) C d = (a * (a^q)⁻¹) • coefficient (Q q) C d := by
    rw [coefficient, coefficient, Finset.smul_sum]
    rfl
  rw [h,smul_smul]
  congr 1
  field_simp

theorem coefficient_congr (f : A[×q]→L[ℝ] Y) {C D : Fin K → A}
    (h : ∀ i : Fin K, i.val < d → C i = D i) :
    coefficient f C d = coefficient f D d := by
  apply Finset.sum_congr rfl
  intro v hv
  apply congrArg f
  funext i
  apply h
  have he : degree v = d := (mem_filter.mp hv).2
  have hle : (v i).val + 1 ≤ degree v :=
    single_le_sum (f := fun j => (v j).val+1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem composed_congr (Q : ∀ q : ℕ, A[×q]→L[ℝ] A) {C D : Fin K → A}
    (h : ∀ i : Fin K, i.val < d → C i = D i) :
    composed Q C d = composed Q D d :=
  Finset.sum_congr rfl fun _ _ => coefficient_congr _ h

theorem composed_vanish (Q : ∀ q : ℕ, A[×q]→L[ℝ] A) (h : Q 0 0 = 0) (d : ℕ) :
    composed Q (0 : Fin K → A) d = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro v _
  change Q q 0 = 0
  cases q with
  | zero => exact h
  | succ q => exact (Q _).map_zero

/-- The subspace T can be the real symmetric dilations. This only
requires equality of composed Taylor coefficients on that subspace,
so ordered Taylor representatives need not agree off the subspace. -/
structure History (σ : Fin r → ℝ) (a : ℝ) (B : ℕ → Fin K → A)
    (Q : ℕ → ∀ q : ℕ, A[×q]→L[ℝ] A) (D : A →ₗ[ℝ] A) (T : Submodule ℝ A) : Prop where
  mem : ∀ k i, B k i ∈ T
  recurrence : ∀ k (i : Fin K), B (k+1) i = (2:ℝ) • D (composed (Q k) (B k) i.val)
  clean : ∀ k l, ¬ Transition σ a k → ¬ Transition σ a l →
    retainedRank σ a k = retainedRank σ a l → ∀ C : Fin K → A, (∀ i, C i ∈ T) →
    ∀ d < K, composed (jet (step a k) (Q k)) C d = composed (jet (step a l) (Q l)) C d
  fixes : ∀ k, (∀ i, 2 * step a k < σ i) → Q k 0 0 = 0

def physical (a : ℝ) (B : ℕ → Fin K → A) (k : ℕ) : Fin K → A := step a k • B k

theorem Match.prev (h : Match σ a (d+1) (k+1) (l+1)) : Match σ a d k l := by
  refine ⟨Nat.le_of_succ_le_succ h.1, Nat.le_of_succ_le_succ h.2.1, ?_⟩
  intro j hj
  simpa only [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 j] using
    h.2.2 (j+1) (by omega)

theorem Full.prev (h : Full σ a (d+1) (k+1)) : Full σ a d k := by
  refine ⟨Nat.le_of_succ_le_succ h.1,?_⟩
  intro j hj
  simpa only [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 j] using
    h.2 (j+1) (by omega)

namespace History

variable {B : ℕ → Fin K → A} {Q : ℕ → ∀ q : ℕ, A[×q]→L[ℝ] A}
    {D : A →ₗ[ℝ] A} {T : Submodule ℝ A}

theorem physical_mem (h : History σ a B Q D T) (k : ℕ) (i : Fin K) :
    physical a B k i ∈ T := T.smul_mem _ (h.mem _ _)

theorem update (h : History σ a B Q D T) (ha : 0 < a) (k : ℕ) (i : Fin K) :
    physical a B (k+1) i = D (composed (jet (step a k) (Q k)) (physical a B k) i.val) := by
  rw [physical, physical, Pi.smul_apply, composed_scale (step_pos ha _), map_smul,
    h.recurrence, smul_smul, mul_comm, ← step_half]

/-- One preceding filter is enough for degree one. Each additional
filter determines one further order, regardless of the initial values. -/
theorem eq_of_match (h : History σ a B Q D T) (ha : 0 < a)
    (hm : Match σ a d k l) (i : Fin K) (hi : i.val < d) :
    physical a B k i = physical a B l i := by
  induction d generalizing k l i with
  | zero => omega
  | succ d ih =>
    have hk := hm.1
    have hl := hm.2.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨h₁,h₂,he⟩ := hm.2.2 0 (by omega)
    rw [h.update ha, h.update ha]
    apply congrArg D
    refine (h.clean k l h₁ h₂ he _ (h.physical_mem k) i.val i.isLt).trans ?_
    exact composed_congr _ (fun j hj => ih hm.prev j (by omega))

theorem zero_of_full (h : History σ a B Q D T) (ha : 0 < a)
    (hf : Full σ a d k) (i : Fin K) (hi : i.val < d) :
    physical a B k i = 0 := by
  induction d generalizing k i with
  | zero => omega
  | succ d ih =>
    have hk := hf.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hz : jet (step a k) (Q k) 0 0 = 0 := by
      rw [jet, ContinuousMultilinearMap.smul_apply, h.fixes k (hf.2 0 (by omega)), smul_zero]
    rw [h.update ha, composed_congr _ (D := 0) (fun j hj => ih hf.prev j (by omega)),
      composed_vanish _ hz, map_zero]

theorem all_eq (h : History σ a B Q D T) (ha : 0 < a) (hm : Match σ a K k l) :
    physical a B k = physical a B l :=
  funext fun i => h.eq_of_match ha hm i i.isLt

theorem all_zero (h : History σ a B Q D T) (ha : 0 < a) (hf : Full σ a K k) :
    B k = 0 := by
  have he : step a k • B k = 0 := funext fun i => h.zero_of_full ha hf i i.isLt
  exact (smul_eq_zero.mp he).resolve_left (step_pos ha k).ne'

theorem coeff (h : History σ a B Q D T) (ha : 0 < a) (hσ : ∀ i, 0 < σ i)
    (hη : 0 ≤ η) (ht : ∀ k ∈ tests σ a K, Coeff η (B k)) (k : ℕ) : Coeff η (B k) := by
  intro i
  refine transfer (X := fun l => B l i) (j := 1) ha hσ (by positivity) ?_ ?_
    (fun l hl => ht l hl i) k
  · intro u v hm
    rw [pow_one, pow_one]
    exact h.eq_of_match ha hm i i.isLt
  · intro l hl
    exact congrFun (h.all_zero ha hl) i

/-- The same list controls any fixed ordered multilinear frame test.
The map may be chosen separately for each mask and each power. -/
theorem tested (h : History σ a B Q D T) (ha : 0 < a) (hσ : ∀ i, 0 < σ i)
    (f : A[×q]→L[ℝ] Y) (hq : 0 < q) (d : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ k ∈ tests σ a K, ‖coefficient f (B k) d‖ ≤ b) (k : ℕ) :
    ‖coefficient f (B k) d‖ ≤ b := by
  refine transfer (j := q) ha hσ hb ?_ ?_ ht k
  · intro u v hm
    rw [← coefficient_scale, ← coefficient_scale]
    exact congrArg (fun C => coefficient f C d) (h.all_eq ha hm)
  · intro l hl
    rw [h.all_zero ha hl]
    haveI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    exact Finset.sum_eq_zero fun _ _ => f.map_zero

variable {E F R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem forest {B : ℕ → Fin K → (E →L[ℝ] E)}
    {Q : ℕ → ∀ q : ℕ, (E →L[ℝ] E)[×q]→L[ℝ] (E →L[ℝ] E)}
    {D : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {P : E →L[ℝ] F} {W : R →L[ℝ] E}
    (h : History σ a B Q D T) (ha : 0 < a) (hσ : ∀ i, 0 < σ i)
    (hη : 0 ≤ η) (ht : ∀ k ∈ tests σ a K, Forest η (B k) P W) (k : ℕ) :
    Forest η (B k) P W := by
  intro j hj d hd hK
  exact h.tested ha hσ (productTest P W j) hj d (by positivity)
    (fun l hl => ht l hl j hj d hd hK) k

end History
end Fast.Windows
