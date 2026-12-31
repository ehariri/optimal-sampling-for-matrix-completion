import MatrixCompletion.NAModel

/-! # Enlarging a random mask to a prescribed cardinality

Padding is a single deterministic map on masks. Consequently one padded
law works simultaneously for all increasing events and all input matrices.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

/-- Additional entries can only remove competing rank-r completions. -/
theorem sameRank_mono {n m : ℕ} (r : ℕ) (X : Mat n m) :
    Monotone (fun Ω => SameRankUnique r Ω X) := by
  intro Ω T sub h Y S agree
  exact h Y S (fun e he => agree e (sub he))

/-- A mask law with support on sets of size at most k can be enlarged to a
law on sets of size exactly k that dominates it on every increasing event. -/
theorem pad {n m k : ℕ} {w : Weight n m} (hw : IsLaw w) (hk : k ≤ n*m)
    (hb : ∀ Ω, w Ω ≠ 0 → Ω.card ≤ k) :
    ∃ v : Weight n m, IsLaw v ∧ Fixed v k ∧
      ∀ E : Sample n m → Prop, Monotone E → chance w E ≤ chance v E := by
  have room : k ≤ (univ : Sample n m).card := by simpa [Entry] using hk
  have lift (Ω : Sample n m) : ∃ T : Sample n m, Ω ⊆ T ∧ (w Ω ≠ 0 → T.card = k) := by
    by_cases hz : w Ω = 0
    · exact ⟨Ω,Subset.rfl,fun h => (h hz).elim⟩
    obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ Ω) (hb Ω hz) room
    exact ⟨T,sub,fun _ => size⟩
  choose f sub size using lift
  let v : Weight n m := fun T => ∑ Ω, if f Ω = T then w Ω else 0
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro T
    exact sum_nonneg fun Ω _ => ite_nonneg (hw.1 Ω) le_rfl
  · unfold v
    rw [sum_comm]
    simpa [sum_ite_eq] using hw.2
  · intro T nz
    by_contra ne
    refine nz (sum_eq_zero fun Ω _ => ?_)
    split_ifs with he
    · by_contra hz
      exact ne (he ▸ size Ω hz)
    · rfl
  · intro E mono
    have push : chance v E = ∑ Ω, if E (f Ω) then w Ω else 0 := by
      unfold chance v
      rw [← sum_filter, sum_comm]
      simp [sum_ite_eq]
    rw [push]
    refine sum_le_sum fun Ω _ => ?_
    by_cases h : E Ω
    · rw [if_pos h, if_pos (mono (sub Ω) h)]
    · rw [if_neg h]
      exact ite_nonneg (hw.1 Ω) le_rfl

end MatrixCompletion.Nonadaptive
