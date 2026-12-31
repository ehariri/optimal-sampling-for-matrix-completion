import MatrixCompletion.HigherDetUpperSeed

/-! # Propagation of rank-two agreement by interpolation through a pivot minor -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m p : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ} {H : Sample n m}
  {i a k : Fin n} {j b l : Fin m} {X Y : Mat n m}

def enriched (H : Sample n m) (i : Fin n) (j : Fin m) : Sample n m :=
  H ∪ (({i} : Finset (Fin n)) ×ˢ univ) ∪ (univ ×ˢ ({j} : Finset (Fin m)))

structure SameData (H : Sample n m) (i : Fin n) (j : Fin m)
    (X Y : Mat n m) : Prop where
  edge : ∀ k l, (k,l) ∈ H → X k l = Y k l
  row : ∀ l, X i l = Y i l
  col : ∀ k, X k j = Y k j

theorem same_of_proj (eq : sampleProj (enriched H i j) X = sampleProj (enriched H i j) Y) :
    SameData H i j X Y := by
  have entry (k l) (h : (k,l) ∈ enriched H i j) : X k l = Y k l := by
    simpa only [sampleProj,if_pos h] using congrFun (congrFun eq k) l
  exact ⟨fun k l h => entry k l (by simp [enriched,h]),
    fun l => entry i l (by simp [enriched]),fun k => entry k j (by simp [enriched])⟩

theorem SameData.det (eq : SameData H i j X Y) (e : (a,b) ∈ H) :
    minor X i j a b = minor Y i j a b := by
  rw [minor,eq.edge a b e,eq.row,eq.row,eq.col a,minor]

/-- The same oriented pivot minor handles zero and nonzero pivot entries. -/
theorem move (P : CompactSVD X 2) (Q : CompactSVD Y 2)
    (eq : SameData H i j X Y) (anchor : (a,b) ∈ H) (nz : minor X i j a b ≠ 0)
    (k : Fin n) (l : Fin m) :
    (X k b = Y k b → X a l = Y a l → X k l = Y k l) ∧
    (minor X i j k b ≠ 0 → (k,l) ∈ H → X k b = Y k b → X a l = Y a l) ∧
    (minor X i j a l ≠ 0 → (k,l) ∈ H → X a l = Y a l → X k b = Y k b) := by
  have rhs := cross_eq Q i a k j b l
  rw [← eq.det anchor,← eq.edge a b anchor,← eq.col k,← eq.row l,← eq.row b,
    ← eq.col a,← eq.row j] at rhs
  have lhs := cross_eq P i a k j b l
  refine ⟨?_,?_,?_⟩
  · intro h1 h2
    apply mul_left_cancel₀ nz
    rw [lhs,rhs,h1,h2]
  · intro nn e h
    apply mul_left_cancel₀ nn
    rw [← eq.edge k l e,← h] at rhs
    unfold minor
    linear_combination rhs - lhs
  · intro nn e h
    apply mul_left_cancel₀ nn
    rw [← eq.edge k l e,← h] at rhs
    unfold minor
    linear_combination rhs - lhs

theorem witnesses (P : CompactSVD X 2) (nz : minor X i j a b ≠ 0) :
    (∀ k l, minor X i j k l ≠ 0 → minor X i j k b ≠ 0 ∧ minor X i j a l ≠ 0) := by
  intro k l ne
  rw [minor_eq P] at nz ne
  simp only [minor_eq P,ne_eq,mul_eq_zero,not_or] at nz ne ⊢
  exact ⟨⟨ne.1,nz.2⟩,⟨nz.1,ne.2⟩⟩

theorem propagate (P : CompactSVD X 2) (Q : CompactSVD Y 2)
    (eq : SameData H i j X Y) (anchor : (a,b) ∈ H) (nz : minor X i j a b ≠ 0)
    {A : Finset (Fin n)} {B : Finset (Fin m)}
    (ar : ∀ k ∈ A, ∃ l, (k,l) ∈ H ∧ minor X i j k l ≠ 0)
    (bc : ∀ l ∈ B, ∃ k, (k,l) ∈ H ∧ minor X i j k l ≠ 0)
    {I : Finset (Fin n)} {J : Finset (Fin m)}
    (run : ∀ (r : Fin n → Prop) (c : Fin m → Prop),
      (∀ k ∈ I, r k) → (∀ l ∈ J, c l) →
      (∀ k ∈ A, ∀ l, (k,l) ∈ H → r k → c l) →
      (∀ l ∈ B, ∀ k, (k,l) ∈ H → c l → r k) →
      (∀ k, r k) ∧ ∀ l, c l)
    (ri : ∀ k ∈ I, X k b = Y k b) (cj : ∀ l ∈ J, X a l = Y a l) : X = Y := by
  have step := move P Q eq anchor nz
  have rows (k) (hk : k ∈ A) (l) : (k,l) ∈ H → X k b = Y k b → X a l = Y a l := by
    obtain ⟨l',_,h⟩ := ar k hk
    exact (step k l).2.1 (witnesses P nz k l' h).1
  have cols (l) (hl : l ∈ B) (k) : (k,l) ∈ H → X a l = Y a l → X k b = Y k b := by
    obtain ⟨k',_,h⟩ := bc l hl
    exact (step k l).2.2 (witnesses P nz k' l h).2
  obtain ⟨r,c⟩ := run (fun k => X k b = Y k b) (fun l => X a l = Y a l) ri cj rows cols
  exact Matrix.ext fun k l => (step k l).1 (r k) (c l)

end
end MatrixCompletion.Nonadaptive.HigherDet
