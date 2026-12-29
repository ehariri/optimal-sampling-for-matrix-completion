import MatrixCompletion.NAPoint
import MatrixCompletion.NACUR

/-! # What a decoder may see

For each score profile a plan can choose a mask distribution. A finite record
with that mask marginal can also expose the order, multiplicities or any
sampling randomness. Only the score profile can affect the law of the record.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ : ℝ} {w : Weight n m} {z : Scores n m}

/-- The same decoder and record law work across the entire score fiber. -/
def Solves (r : ℕ) (δ : ℝ) (z : Scores n m) (w : Weight n m) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ E : Sample n m → Prop,
      chance w E = ∑ t, if E (f t) then p t else 0) ∧
    ∃ A : RectDecoder β n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S = z → rectRecordRisk univ f p A X ≤ δ

theorem mask_solves (hw : IsLaw w) (A : RectDecoder (Sample n m) n m)
    (good : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z → maskRisk w A X ≤ δ) :
    Solves r δ z w :=
  ⟨Sample n m, inferInstance, id, w, hw.1, hw.2, fun _ => rfl, A, good⟩

theorem rank_solves (hw : IsLaw w)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
      1 - δ ≤ chance w (fun Ω => SameRankUnique r Ω X)) : Solves r δ z w := by
  refine mask_solves hw (rankDecoder n m r) fun X S eq => ?_
  exact (rankDecoder_risk hw S).trans (sub_le_comm.mp (h X S eq))

theorem nuclear_solves (hw : IsLaw w)
    (h : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
      1 - δ ≤ chance w (fun Ω => UniqueRecovery Ω X)) : Solves r δ z w := by
  refine mask_solves hw (decisionRule id) fun X S eq => ?_
  exact (decision_records univ id w (fun x _ => hw.1 x) hw.2 X).trans
    (sub_le_comm.mp (h X S eq))

theorem full_solves (r : ℕ) (hd : 0 ≤ δ) (z : Scores n m) :
    Solves r δ z (point univ) := by
  refine nuclear_solves (point_law _) fun X _ _ => ?_
  rw [chance_point, if_pos (uniqueRecovery_univ X)]
  exact sub_le_self _ hd

/-- Success requires hitting the hiding sets even for a decoder that sees
a refinement of the mask, such as an ordered record. -/
theorem Solves.hits (ok : Solves r δ z w) (F : PairedInputs n m)
    (hz : ∀ b, ∃ S : CompactSVD (F.matrix b) r, scores S = z) :
    1 - 2*δ ≤ chance w (hitsAll F.cells) := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨b,low⟩ := rect_records F univ f p (fun t _ => hp t) mass _ (law (hitsAll F.cells)) A
  obtain ⟨S,eq⟩ := hz b
  linarith only [low, hA _ S eq]

theorem flat_realized (hn : 0 < n) (hm : 0 < m) (F : HiddenFamily n m r 1) :
    Realized r (flat n m r) := by
  obtain ⟨b⟩ := F.inhabited
  obtain ⟨S,hi,_⟩ := F.admissible b
  exact ⟨_,S,scores_flat S hn hm hi⟩

theorem Solves.flat_hits (ok : Solves r δ (flat n m r) w)
    (hn : 0 < n) (hm : 0 < m) (F : HiddenFamily n m r 1) :
    1 - 2*δ ≤ chance w (hitsAll F.cells) := by
  refine ok.hits F.toPairedInputs fun b => ?_
  obtain ⟨S,hi,_⟩ := F.admissible b
  exact ⟨S,scores_flat S hn hm hi⟩

theorem cost_le_of_support {b : ℝ} (hw : IsLaw w)
    (hb : ∀ Ω, w Ω ≠ 0 → (Ω.card:ℝ) ≤ b) : cost w ≤ b := by
  calc
    _ ≤ ∑ Ω, w Ω * b := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases h : w Ω = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (hb Ω h) (hw.1 Ω)
    _ = b := by rw [← sum_mul, hw.2, one_mul]

end
end MatrixCompletion.Nonadaptive
