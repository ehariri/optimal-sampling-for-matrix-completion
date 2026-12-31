import Corollary3.Rates
import Corollary3.Uniform
import Fast.LowerProbSigns
import Fast.LowerProbLaw

/-! # The recovery experiment as an admissible sampling experiment

The two libraries have separate copies of the SVD structure. Keep the
same factors and singular values. The input matrices, observed records,
and conditional probability laws of the outputs agree definitionally.
-/

namespace Corollary3
noncomputable section
open Finset MatrixCompletion MatrixCompletion.Nonadaptive Fast.LowerBound
open scoped Classical

variable {n m k r : ℕ} {p μ : ℝ} {X : Mat n m}

/-- Copy the complete SVD witness, without changing the matrix. -/
def toRecovery (S : CompactSVD X r) : RecoveryMatrix.CompactSVD X r :=
  ⟨S.U, S.V, S.σ, S.orthU, S.orthV, S.positive, S.reconstruct⟩

theorem same_incoherence (S : CompactSVD X r) :
    RecoveryMatrix.Incoherent (toRecovery S) μ ↔ Incoherent S μ := Iff.rfl

/-- The sampling risk is exactly one minus the recovery success average. -/
theorem risk_eq (w : Law (Entry n m)) (A : Decoder n m) (M : Mat n m) :
    maskRisk w.w A M = 1 - w.avg (success A M) := by
  change (∑ T, w.w T * (1 - success A M T)) = _
  simp only [mul_sub, mul_one, sum_sub_distrib, w.total, Law.avg]

/-- The specified algorithm itself is a witness. Its only record is the
mask, so it needs no extra information about the input. -/
def Witness (d : Model) (r : ℕ) (μ : ℝ) (k : ℕ) (w : Weight n m)
    (A : Decoder n m) : Prop :=
  IsLaw w ∧ Allowed d k w ∧ cost w = k ∧
    ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S μ → maskRisk w A X ≤ 1/10

theorem Witness.feasible {d : Model} {w : Weight n m} {A : Decoder n m}
    (h : Witness d r μ k w A) : BlindFeasible d n m r μ (1/10) k := by
  obtain ⟨law, allowed, spend, risk⟩ := h
  exact ⟨k, w, law, allowed, spend.le, Sample n m, inferInstance, id, w,
    law.1, law.2, fun _ => rfl, A, risk⟩

theorem bernoulli_witness (A : Decoder n m) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (spend : p * ((n : ℝ)*m) = k)
    (ok : ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S μ →
       9/10 ≤ Fast.MaskAverage.bernoulli p (success A X)) :
    Witness .bernoulli r μ k (Law.bern (Entry n m) hp hp').w A := by
  let w := Law.bern (Entry n m) hp hp'
  have law : IsLaw w.w := ⟨w.nonneg, w.total⟩
  have factor (B : Sample n m) :
      chance w.w (fun Ω => Disjoint Ω B) = ∏ _e ∈ B, (1-p) := by
    rw [prod_const, ← Law.miss_bern hp hp' B]
    unfold chance Law.miss
    refine sum_congr rfl fun Ω _ => ?_
    by_cases h : Disjoint Ω B <;> simp only [h, if_true, if_false, w]
  have ind : Independent w.w :=
    ⟨fun _ => 1-p, fun _ => sub_nonneg.mpr hp', fun _ => sub_le_self _ hp, factor⟩
  refine ⟨law, ind, ?_, ?_⟩
  · rw [independent_cost law (fun _ => 1-p) factor]
    simp only [sub_sub_cancel, sum_const, nsmul_eq_mul, card_univ, Entry,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_comm _ _).trans spend
  · intro M S inc
    rw [risk_eq, Law.avg_bern]
    linarith only [ok M S inc]

/-- An identity of mask laws, valid for every legal sample count. -/
theorem successive_eq (hn : 0 < n) (hm : 0 < m) (hk : k ≤ n*m) :
    successiveWeight (uniformLaw hn hm) k =
      (Law.uniform (Entry n m) (show k ≤ Fintype.card (Entry n m) by
        simpa [Entry] using hk)).w := by
  funext T
  rw [corollary3_uniform hn hm hk]
  simp only [Law.uniform, Entry, Fintype.card_prod, Fintype.card_fin]

theorem successive_witness (A : Decoder n m)
    (hn : 0 < n) (hm : 0 < m) (hk : k ≤ n*m)
    (ok : ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S μ →
       9/10 ≤ Fast.MaskAverage.fixed k (success A X)) :
    Witness .successive r μ k (successiveWeight (uniformLaw hn hm) k) A := by
  have full : SuccessiveDraw.active (uniformLaw hn hm) = univ := by
    ext x
    simp only [SuccessiveDraw.active, mem_filter, mem_univ, true_and, iff_true, uniformLaw]
    positivity
  have fit : k ≤ (SuccessiveDraw.active (uniformLaw hn hm)).card := by
    simpa [full, Entry] using hk
  have law := successive_exists (uniformLaw hn hm) k fit
  refine ⟨law.isLaw, law, fixed_cost law.isLaw law.fixed, ?_⟩
  intro M S inc
  rw [successive_eq hn hm hk, risk_eq, Law.avg_uniform]
  linarith only [ok M S inc]

end
end Corollary3
