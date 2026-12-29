import MatrixCompletion.FrProjectBase
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # A supply of rational slopes with common bounded ratio alphabets -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset

/-- A positive, bounded sequence has arbitrarily late values within a
factor of two of all earlier values in a prescribed multiplicative window. -/
private theorem window (g : ℕ → ℝ) (lo : ∀ n, 0 < n → 0 < g n) (hi : ∀ n, g n ≤ 1)
    {m : ℕ} (hm : 1 < m) :
    ∃ n, m ≤ n ∧ ∀ k, 0 < k → k ≤ n → n ≤ m*k → g n ≤ 2*g k := by
  by_contra! bad
  obtain ⟨i,hi',best⟩ := exists_min_image (Icc 1 m) g ⟨1,mem_Icc.mpr ⟨le_rfl,hm.le⟩⟩
  have pos := lo i (mem_Icc.mp hi').1
  have base (n : ℕ) (hn : 0 < n) : g i ≤ g n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : m ≤ n
      · obtain ⟨k,hk,le,_,lt⟩ := bad n e
        have kn : k < n := by
          refine le.lt_of_ne ?_
          rintro rfl
          linarith [lo k hk]
        linarith [ih k kn hk]
      · exact best n (mem_Icc.mpr ⟨hn,le_of_not_ge e⟩)
  have growth (t n : ℕ) (h : m^t ≤ n) : 2^t*g i ≤ g n := by
    induction t generalizing n with
    | zero =>
      rw [pow_zero,one_mul]
      exact base _ (by simpa using h)
    | succ t ih =>
      rw [pow_succ'] at h ⊢
      obtain ⟨k,_,_,le,lt⟩ := bad n ((Nat.le_mul_of_pos_right m
        (pow_pos (show 0 < m by omega) t)).trans h)
      have kt := Nat.le_of_mul_le_mul_left (h.trans le) (by omega : 0 < m)
      linarith [ih k kt]
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (1/g i) (show (1:ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ pos).mp ht).not_ge ((growth t _ le_rfl).trans (hi _))

/-- Fractions of positive integers with numerator and denominator bounded by n. -/
def alphabet (n : ℕ) : Finset ℝ :=
  (Icc 1 n ×ˢ Icc 1 n).image (fun x => (x.1:ℝ) / x.2)

theorem alphabet_size (n : ℕ) : n ≤ (alphabet n).card ∧ (alphabet n).card ≤ n^2 := by
  constructor
  · by_cases hn : 0 < n
    · have sub : (Icc 1 n).image Nat.cast ⊆ alphabet n := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨(y,1),mem_product.mpr ⟨hy,mem_Icc.mpr ⟨le_rfl,hn⟩⟩,by simp⟩
      have := card_le_card sub
      rw [card_image_of_injective _ Nat.cast_injective] at this
      simpa using this
    · omega
  · exact card_image_le.trans (by simp [card_product,pow_two])

/-- A scale at which dividing the alphabet height by any prescribed
small factor shrinks cardinality at most quadratically. -/
theorem alphabet_window (M : ℕ) :
    ∃ n, M < n ∧ ∀ d, 0 < d → d ≤ M →
      ((alphabet n).card : ℝ) ≤ 8 * (d:ℝ)^2 * (alphabet (n / d)).card := by
  let g (n : ℕ) : ℝ := (alphabet n).card / (n:ℝ)^2
  have lo (n) (hn : 0 < n) : 0 < g n := by
    have := hn.trans_le (alphabet_size n).1
    unfold g
    positivity
  have hi (n) : g n ≤ 1 := by
    by_cases hn : n = 0
    · simp [g,hn]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (alphabet_size n).2
  obtain ⟨n,hn,good⟩ := window g lo hi (show 1 < 2*M+2 by omega)
  refine ⟨n,by omega,?_⟩
  intro d hd dm
  let k := n / d
  have hk : 0 < k := Nat.div_pos (by omega) hd
  have le : n ≤ 2*d*k := by
    have aux : n < d*(k+1) := Nat.lt_mul_div_succ n hd
    have h := Nat.mul_le_mul_left d (show k+1 ≤ 2*k by omega)
    nlinarith
  have e := good k hk (Nat.div_le_self ..) (le.trans (Nat.mul_le_mul_right _ (by omega)))
  have np : 0 < n := by omega
  have hle : (n:ℝ) ≤ 2 * (d:ℝ) * k := by exact_mod_cast le
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  unfold g at e
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at e
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
  refine e.trans ?_
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  change _ = 8 * (d:ℝ)^2 * (alphabet k).card * (k:ℝ)^2
  ring

theorem prime_pool (K : ℝ) :
    ∃ P : Finset Nat.Primes, K < ∑ p ∈ P, 1/((p:ℕ):ℝ) := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun i => by
    change 0 ≤ 1/((i:ℕ):ℝ)
    positivity) h)

def slope (p : Nat.Primes) (u : ℕ) : ℝ := u / (2 * ((p:ℕ):ℝ))

theorem slope_range (p : Nat.Primes) {u : ℕ} (h : u ∈ Ico 1 (p:ℕ)) :
    0 < slope p u ∧ slope p u < 1/2 := by
  obtain ⟨hu,hup⟩ := mem_Ico.mp h
  have hp := p.property.pos
  have hp' : (u:ℝ) < ((p:ℕ):ℝ) := by exact_mod_cast hup
  unfold slope
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem slope_inj {p q : Nat.Primes} {u v : ℕ}
    (hu : u ∈ Ico 1 (p:ℕ)) (hv : v ∈ Ico 1 (q:ℕ)) (h : slope p u = slope q v) :
    p = q ∧ u = v := by
  have hp := p.property.pos
  have hq := q.property.pos
  unfold slope at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have key : u * (q:ℕ) = v * (p:ℕ) := by
    exact_mod_cast (show (u:ℝ) * ((q:ℕ):ℝ) = v * ((p:ℕ):ℝ) by linarith)
  have dvd : (p:ℕ) ∣ u * (q:ℕ) := key ▸ dvd_mul_left _ _
  have pq : (p:ℕ) ∣ (q:ℕ) := (p.property.dvd_mul.mp dvd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hu).1 (mem_Ico.mp hu).2)
  have e : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp pq)
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp key⟩

end
end MatrixCompletion.Nonadaptive.Four
