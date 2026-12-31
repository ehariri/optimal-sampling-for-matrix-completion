import Fast.WindowsHistory
import Fast.ComparisonScales
import Fast.ComparisonDilation

/-!
# Simultaneous comparison tests for a fixed compact SVD

The cases below are deterministic before sampling. The selected scale
may depend on the realized mask. The history theorem is used only after
selection, so the bounds for the test maps can use the same mask.
-/

open Finset Fast.Comparison Fast.Recovery Fast.Isometry Fast.Numerics
open scoped Classical
noncomputable section

namespace Fast.Windows

variable {n r K k : ℕ} {a p δ μ η : ℝ} {σ : Fin r → ℝ}
    {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {Ω : Finset (Entry n)}

/-- The deterministic list of (initial value, stage) pairs, before
adding degree, power and test-map indices. -/
def casesList (X : Mat n) (σ : Fin r → ℝ) (K : ℕ) : Finset (ℝ × ℕ) :=
  (scaleList X).biUnion fun a => (tests σ a K).image fun k => (a,k)

@[simp] theorem mem_casesList {X : Mat n} :
    (a,k) ∈ casesList X σ K ↔ a ∈ scaleList X ∧ k ∈ tests σ a K := by
  simp [casesList]

theorem casesList_card (X : Mat n) (σ : Fin r → ℝ) (K : ℕ) :
    (casesList X σ K).card ≤ n^2 * (doublings n + 1) * (K + 2*r*(K+1)) := by
  apply (card_biUnion_le_card_mul _ _ (K + 2*r*(K+1))
    (fun a _ => card_image_le.trans (tests_card σ a K))).trans
  exact Nat.mul_le_mul_right _ (scaleList_card X)

theorem cutoff_le_dim (hn : 4096 ≤ n) : cutoff n ≤ n := by
  rw [cutoff, Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hn' : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / 2^12 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at he
  norm_num at he
  nlinarith only [he, hn', Real.log_two_gt_d9]

theorem doublings_le_dim (hn : 16 ≤ n) : doublings n ≤ n := by
  rw [doublings, Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / 2^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hp.le]
  norm_num at he
  nlinarith only [he, hn', Real.log_two_gt_d9]

theorem casesList_card_large (X : Mat n) (σ : Fin r → ℝ)
    (hn : 16 ≤ n) (hr : r ≤ n) (hK : K ≤ n) :
    (casesList X σ K).card ≤ n^6 := by
  refine (casesList_card X σ K).trans ?_
  have hd : doublings n + 1 ≤ 2*n := by have := doublings_le_dim hn; omega
  have hk : K + 2*r*(K+1) ≤ 5*n^2 := by
    have h := Nat.mul_le_mul (show 2*r ≤ 2*n by omega) (show K+1 ≤ 2*n by omega)
    nlinarith only [hK, h, hn]
  calc
    _ ≤ n^2 * (2*n) * (5*n^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hk
    _ = 10*n^5 := by ring
    _ ≤ n*n^5 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- A tree test and, for each power, two sides with one ordinary,
n weighted and n coordinate tests. The extra degree index is common. -/
abbrev Channel (n K : ℕ) :=
  Fin K × (Unit ⊕ (Fin K × Bool × (Unit ⊕ Fin n ⊕ Fin n)))

theorem channel_card (n K : ℕ) :
    Fintype.card (Channel n K) = K * (1 + K * (2 * (1 + n + n))) := by
  simp [Channel,add_assoc]

theorem channel_card_large (hn : 16 ≤ n) (hK : K ≤ n) :
    Fintype.card (Channel n K) ≤ n^4 := by
  rw [channel_card]
  have hu := Nat.mul_le_mul hK (show 2*(1+n+n) ≤ 6*n by omega)
  have hv : 1 + K * (2 * (1+n+n)) ≤ 7*n^2 := by nlinarith only [hu,hn]
  calc
    _ ≤ n * (7*n^2) := Nat.mul_le_mul hK hv
    _ = 7*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

def allCases (X : Mat n) (σ : Fin r → ℝ) (K : ℕ) :
    Finset ((ℝ × ℕ) × Channel n K) := casesList X σ K ×ˢ univ

theorem allCases_card (X : Mat n) (σ : Fin r → ℝ)
    (hn : 16 ≤ n) (hr : r ≤ n) (hK : K ≤ n) :
    (allCases X σ K).card ≤ n^10 := by
  rw [allCases, card_product, card_univ]
  exact (Nat.mul_le_mul (casesList_card_large X σ hn hr hK)
    (channel_card_large hn hK)).trans_eq (pow_add n 6 4).symm

variable {B : ℕ → Fin K → Sq (2*n)}
    {Q : ℕ → ∀ q : ℕ, Sq (2*n)[×q]→L[ℝ] Sq (2*n)}
    {D : Sq (2*n) →ₗ[ℝ] Sq (2*n)} {T : Submodule ℝ (Sq (2*n))}
    {w : Entry n → ℝ} {m : ℝ}

theorem History.side {b : Entry n ≃ Entry n} {W : Numerics.Block (2*n) (2*r)}
    {P : Numerics.Block n (2*n)}
    (h : History σ a B Q D T) (ha : 0 < a) (hσ : ∀ i, 0 < σ i)
    (hη : 0 ≤ η) (ht : ∀ k ∈ tests σ a K, Tests b w m η (B k) W P) (k : ℕ) :
    Tests b w m η (B k) W P :=
  ⟨h.forest ha hσ hη (fun l hl => (ht l hl).ordinary) k,
   fun i => h.forest ha hσ hη (fun l hl => (ht l hl).weighted i) k,
   fun i => h.forest ha hσ hη (fun l hl => (ht l hl).coordinate i) k⟩

theorem History.coefficients (h : History S.σ a B Q D T) (ha : 0 < a)
    (hη : 0 ≤ η) (ht : ∀ k ∈ tests S.σ a K, Coefficients S w m η (B k)) (k : ℕ) :
    Coefficients S w m η (B k) :=
  ⟨h.coeff ha S.positive hη (fun l hl => (ht l hl).tree) k,
   h.side ha S.positive hη (fun l hl => (ht l hl).left) k,
   h.side ha S.positive hη (fun l hl => (ht l hl).right) k⟩

section Observations
variable [NeZero n]

theorem observed_cases (g : Geometry S μ p δ Ω) (K : ℕ) :
    let z := initial p (observe Ω (vector M))
    0 < z ∧ ∀ k ∈ tests S.σ z K, (z,k) ∈ casesList (vector M) S.σ K := by
  have hm := initial_mem_scaleList g.p_pos g.p_le g.p_inv g.rip g.δ_lo g.δ_hi g.target g.nonzero
  exact ⟨(norm_pos_iff.mpr g.nonzero).trans_le g.initial.2.1,
    fun _ hk => mem_casesList.mpr ⟨hm,hk⟩⟩

theorem stage_scale (d : Run n) (k : ℕ) :
    step (initial d.p (observe d.Ω d.M)) k = d.scale (k+1) := rfl

/-- Select the actual rounded scale using the RIP event. Test maps,
coefficient arrays and the selection can all use this same mask. -/
theorem observed_coefficients (g : Geometry S μ p δ Ω) (hη : 0 ≤ η)
    (C : ℝ → ℕ → Fin K → Sq (2*n))
    (h : History S.σ (initial p (observe Ω (vector M)))
      (C (initial p (observe Ω (vector M)))) Q D T)
    (ht : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K →
      Coefficients S (weights Ω p) (Real.sqrt (μ*r/n)) η (C a k)) (k : ℕ) :
    Coefficients S (weights Ω p) (Real.sqrt (μ*r/n)) η
      (C (initial p (observe Ω (vector M))) k) := by
  obtain ⟨ha,hl⟩ := observed_cases g K
  exact h.coefficients ha hη (fun l hm => ht _ l (hl l hm)) k

end Observations
end Fast.Windows
