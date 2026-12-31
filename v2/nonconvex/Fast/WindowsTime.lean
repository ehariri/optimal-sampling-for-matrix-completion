import Mathlib

/-!
# A deterministic list of stages for the whole infinite run

Stage k uses scale a_{k+1}. Include the first K stages, each transition,
and the next K stages after every transition. Between those stages, the
strongest remaining test is at the next transition itself, whose past
is still clean. Beyond the last such window every retained coefficient
vanishes. This avoids counting rank tuples separately.
-/

open Finset
open scoped Classical
noncomputable section
namespace Fast.Windows

variable {r K k l : ℕ} {a : ℝ} {σ : Fin r → ℝ}

/-- The scale at the input of stage k, in the indexing of Recovery.Run. -/
def step (a : ℝ) (k : ℕ) := a * (1 / 2 : ℝ)^(k+1)

theorem step_pos (ha : 0 < a) (k : ℕ) : 0 < step a k := by
  unfold step
  positivity

theorem step_anti (ha : 0 < a) : Antitone (step a) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hij)) ha.le

theorem step_add (a : ℝ) (k l : ℕ) : step a k = 2^l * step a (k+l) := by
  unfold step
  rw [show k + l + 1 = k + 1 + l by omega, pow_add _ (k+1) l, one_div, inv_pow, inv_pow]
  field_simp

theorem step_half (a : ℝ) (k : ℕ) : step a k = 2 * step a (k+1) := by
  simpa using step_add a k 1

private def band (a x : ℝ) (w k : ℕ) := step a k ≤ x ∧ x ≤ 2^w * step a k

private def bandTimes (a x : ℝ) (w : ℕ) : Finset ℕ :=
  if h : ∃ k, band a x w k then
    (Icc (Nat.find h) (Nat.find h + w)).filter (band a x w)
  else ∅

private theorem bandTimes_card (a x : ℝ) (w : ℕ) :
    (bandTimes a x w).card ≤ w + 1 := by
  unfold bandTimes
  split
  · apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  · simp

private theorem mem_bandTimes (ha : 0 < a) (x : ℝ) (w k : ℕ) :
    k ∈ bandTimes a x w ↔ band a x w k := by
  unfold bandTimes
  split
  next h =>
    rw [mem_filter, mem_Icc]
    refine ⟨And.right, fun hk => ⟨⟨Nat.find_min' h hk, ?_⟩, hk⟩⟩
    by_contra! he
    have h₀ := (Nat.find_spec h).1
    have h₁ := step_anti ha (Nat.succ_le_of_lt he)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 2^w)
    rw [step_add a (Nat.find h) w, step_half a (Nat.find h + w)] at h₀
    have h₃ := mul_pos (by positivity : (0:ℝ) < 2^w)
      (step_pos ha (Nat.find h + w + 1))
    linarith only [h₀, h₂, hk.2, h₃]
  next h =>
    exact ⟨fun hk => False.elim (notMem_empty _ hk), fun hk => False.elim (h ⟨k,hk⟩)⟩

/-- A singular value is in the closed transition band. -/
def Transition (σ : Fin r → ℝ) (a : ℝ) (k : ℕ) : Prop :=
  ∃ i, step a k ≤ σ i ∧ σ i ≤ 2 * step a k

def transitions (σ : Fin r → ℝ) (a : ℝ) : Finset ℕ :=
  univ.biUnion fun i => bandTimes a (σ i) 1

theorem mem_transitions (ha : 0 < a) :
    k ∈ transitions σ a ↔ Transition σ a k := by
  simp [transitions, mem_bandTimes ha, band, Transition]

theorem transitions_card (σ : Fin r → ℝ) (a : ℝ) :
    (transitions σ a).card ≤ 2*r := by
  refine (card_biUnion_le_card_mul _ _ 2 (fun _ _ => bandTimes_card _ _ 1)).trans ?_
  simp [mul_comm]

/-- Occupied stages where a fresh Gaussian test is needed. -/
def occupied (σ : Fin r → ℝ) (a : ℝ) : Finset ℕ :=
  univ.biUnion fun i => bandTimes a (8 * σ i) 7

theorem mem_occupied (ha : 0 < a) :
    k ∈ occupied σ a ↔ ∃ i, step a k / 8 ≤ σ i ∧ σ i ≤ 16 * step a k := by
  simp only [occupied, mem_biUnion, mem_univ, true_and, mem_bandTimes ha, band]
  apply exists_congr
  intro i
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem occupied_card (σ : Fin r → ℝ) (a : ℝ) : (occupied σ a).card ≤ 8*r := by
  refine (card_biUnion_le_card_mul _ _ 8 (fun _ _ => bandTimes_card _ _ 7)).trans ?_
  simp [mul_comm]

def retainedRank (σ : Fin r → ℝ) (a : ℝ) (k : ℕ) :=
  (univ.filter fun i => 2 * step a k < σ i).card

theorem same_rank (ha : 0 < a) (h : ¬ Transition σ a k) :
    retainedRank σ a k = retainedRank σ a (k+1) := by
  unfold retainedRank
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ← step_half]
  constructor
  · intro hi
    linarith only [step_pos ha k, hi]
  · exact fun hi => lt_of_not_ge (fun he => h ⟨i, hi.le, he⟩)

theorem rank_on_interval {s t : ℕ} (ha : 0 < a) (hst : s ≤ t)
    (h : ∀ u, s ≤ u → u < t → ¬ Transition σ a u) :
    retainedRank σ a s = retainedRank σ a t := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    exact (ih (fun u hsu hut => h u hsu (by omega))).trans
      (same_rank ha (h t hst (by omega)))

/-- Equality of the clean rank tuple, in reverse chronological order. -/
def Match (σ : Fin r → ℝ) (a : ℝ) (K k l : ℕ) : Prop :=
  K ≤ k ∧ K ≤ l ∧ ∀ j < K,
    ¬ Transition σ a (k-1-j) ∧ ¬ Transition σ a (l-1-j) ∧
    retainedRank σ a (k-1-j) = retainedRank σ a (l-1-j)

/-- Full retention at every filter in the window. -/
def Full (σ : Fin r → ℝ) (a : ℝ) (K k : ℕ) : Prop :=
  K ≤ k ∧ ∀ j < K, ∀ i, 2 * step a (k-1-j) < σ i

theorem match_of_interval (ha : 0 < a) (hk : K ≤ k) (hl : k ≤ l)
    (h : ∀ u, k-K ≤ u → u < l → ¬ Transition σ a u) : Match σ a K k l := by
  refine ⟨hk, hk.trans hl, ?_⟩
  intro j hj
  refine ⟨h _ (by omega) (by omega), h _ (by omega) (by omega), ?_⟩
  exact rank_on_interval ha (by omega) (fun u hu hu' => h u (by omega) (by omega))

private theorem step_small (ha : 0 < a) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∃ u ≥ k, step a u ≤ x := by
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (a/x) (by norm_num : (1:ℝ) < 2)
  refine ⟨max k u, le_max_left _ _, (step_anti ha (le_max_right k u)).trans ?_⟩
  rw [step, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h₁ := (div_lt_iff₀ hx).mp hu
  rw [pow_succ]
  linarith only [h₁,ha]

private theorem full_of_never (ha : 0 < a) (hσ : ∀ i, 0 < σ i)
    (h : ∀ u ≥ k, ¬ Transition σ a u) : ∀ i, 2 * step a k < σ i := by
  intro i
  have hex := step_small ha (hσ i) k
  have hmin := Nat.find_spec hex
  have he : Nat.find hex = k := by
    by_contra! hne
    let m := Nat.find hex - 1
    have hm : m+1 = Nat.find hex := by unfold m; omega
    have hm' : k ≤ m := by unfold m; omega
    have hle : σ i < step a m :=
      lt_of_not_ge (fun hle => Nat.find_min hex (by omega) ⟨hm',hle⟩)
    rw [step_half a m, hm] at hle
    exact h _ hmin.1 ⟨i,hmin.2,hle.le⟩
  rw [he] at hmin
  exact lt_of_not_ge (fun hle => h k le_rfl ⟨i,hmin.2,hle⟩)

/-- One common finite list, independent of the degree, the frame test,
and the realization of the sampling mask. -/
def tests (σ : Fin r → ℝ) (a : ℝ) (K : ℕ) : Finset ℕ :=
  range K ∪ ((transitions σ a) ×ˢ range (K+1)).image (fun p => p.1 + p.2)

theorem tests_card (σ : Fin r → ℝ) (a : ℝ) (K : ℕ) :
    (tests σ a K).card ≤ K + 2*r*(K+1) := by
  apply (card_union_le _ _).trans
  rw [card_range]
  apply Nat.add_le_add_left
  apply card_image_le.trans
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ (transitions_card _ _)

theorem near_test {u : ℕ} (ha : 0 < a) (h : Transition σ a u) (h₁ : u ≤ k)
    (h₂ : k ≤ u+K) : k ∈ tests σ a K := by
  apply mem_union_right
  exact mem_image.mpr ⟨(u,k-u),mem_product.mpr
    ⟨(mem_transitions ha).mpr h, mem_range.mpr (by omega)⟩, by dsimp; omega⟩

/-- A stage is tested, or a later test has the same clean window,
or the entire history window retains every singular value. -/
theorem cover (ha : 0 < a) (hσ : ∀ i, 0 < σ i) (K k : ℕ) :
    k ∈ tests σ a K ∨ (∃ l ∈ tests σ a K, k ≤ l ∧ Match σ a K k l) ∨ Full σ a K k := by
  by_cases hk : k ∈ tests σ a K
  · exact Or.inl hk
  right
  have hk' : K ≤ k := Nat.le_of_not_lt fun he => hk (mem_union_left _ (mem_range.mpr he))
  have hback (u : ℕ) (h₁ : k-K ≤ u) (h₂ : u ≤ k) : ¬ Transition σ a u :=
    fun hu => hk (near_test ha hu h₂ (by omega))
  by_cases hex : ∃ u, k ≤ u ∧ Transition σ a u
  · obtain ⟨hle, ht⟩ := Nat.find_spec hex
    refine Or.inl ⟨_, near_test ha ht le_rfl (Nat.le_add_right _ _), hle,
      match_of_interval ha hk' hle ?_⟩
    intro u h₁ h₂
    by_cases h : u ≤ k
    · exact hback _ h₁ h
    · exact fun hu => Nat.find_min hex h₂ ⟨by omega,hu⟩
  · refine Or.inr ⟨hk', fun j hj => full_of_never ha hσ ?_⟩
    intro u hu
    by_cases h : u ≤ k
    · exact hback _ (by omega) h
    · exact fun ht => hex ⟨u,by omega,ht⟩

/-- Uniform control of normalized quantities, including the powers j
for forest coefficients. The physical values are equal on matching
windows and vanish on a full window. -/
theorem transfer {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X : ℕ → Y} {b : ℝ} {j : ℕ} (ha : 0 < a) (hσ : ∀ i, 0 < σ i) (hb : 0 ≤ b)
    (hm : ∀ k l, Match σ a K k l → (step a k)^j • X k = (step a l)^j • X l)
    (hz : ∀ k, Full σ a K k → X k = 0)
    (ht : ∀ k ∈ tests σ a K, ‖X k‖ ≤ b) (k : ℕ) : ‖X k‖ ≤ b := by
  rcases cover ha hσ K k with h | ⟨l,hl,hkl,h⟩ | h
  · exact ht _ h
  · have hk := step_pos ha k
    have hu := step_pos ha l
    have he := congrArg norm (hm k l h)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (step a k)^j)
    exact he.le.trans (mul_le_mul (pow_le_pow_left₀ hu.le (step_anti ha hkl) j)
      (ht _ hl) (norm_nonneg _) (by positivity))
  · rw [hz _ h, norm_zero]
    exact hb

end Fast.Windows
