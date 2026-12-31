import Fast.RawFramesTests

/-! # A fixed test for each frame coefficient shape -/

open Fast.Numerics Fast.Isometry Fast.Oriented Fast.Expansion Fast.Coefficients
open Fast.Recovery (Row cols rows)
open MatrixCompletion (CompactSVD)
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace Fast.RawFrames
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {n r q : ℕ} {M : MatrixCompletion.Mat n n}

def endpoint [NeZero n] (left : Bool) : FrameIndex n → Label n
  | .inl _ => .inl 0
  | .inr (.inl i) => if left then .inr i else .inl i
  | .inr (.inr i) => if left then .inl i else .inr i

def kind : FrameIndex n → Raw.Test
  | .inl _ => .all
  | .inr (.inl _) => .sample
  | .inr (.inr _) => .coord

theorem frame_bound [NeZero n] (S : CompactSVD M r) (h p : ℝ) (left : Bool)
    (z : FrameIndex n) {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1)
    (Ω : Finset (Entry n)) (v : Shape → Sq (2*n)) :
    |frameShape S (weights Ω p) (Real.sqrt h) v q left z (Shape.pack w)| ≤
      |Raw.eval (endpoint left z) h (kind z) (cross p Ω)
        ((List.ofFn fun i => complexify (v (w i))).prod * W S)| := by
  let X := (List.ofFn fun i => v (w i)).prod.comp (block S.U S.V)
  have he : (List.ofFn fun i => complexify (v (w i))).prod * W S = complexify X := by
    rw [complexify_comp,complexify_prod,List.map_ofFn]
    rfl
  rw [he]
  apply le_trans _ (le_abs_self _)
  rcases z with _ | i | i <;> cases left <;>
    simp only [frameShape,sideShape,packed _ _ _ hw,abs_norm,Bool.false_eq_true,
      if_false,if_true,Raw.eval,endpoint,kind]
  · exact plain _ (second_contracts n) X
  · exact plain _ (first_contracts n) X
  · exact weighted (second n) Sum.inr Sum.inr_injective (by intros; rfl) X
      (cross p Ω) (.inl i) (fun j => weights Ω p (i,j)) (row_weights p Ω i)
  · exact weighted (first n) Sum.inl Sum.inl_injective (by intros; rfl) X
      (cross p Ω) (.inr i) (fun j => weights Ω p (j,i)) (column_weights p Ω i)
  · exact coordinate (second n) i (.inr i) (by intros; rfl) X h
  · exact coordinate (first n) i (.inl i) (by intros; rfl) X h

/-- The label and test type are deterministic for each side and
channel and can be chosen before knowing any shape coefficients. -/
theorem frame [NeZero n] (S : CompactSVD M r) (μ p : ℝ)
    (left : Bool) (z : FrameIndex n) {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    ∃ o : Label n, ∃ a : Raw.Test, ∀ (Ω : Finset (Entry n)) (v : Shape → Sq (2*n)),
      |frameShape S (weights Ω p) (Real.sqrt (μ*r/n)) v q left z (Shape.pack w)| ≤
      |Raw.eval o (μ*r/n) a (cross p Ω)
        ((List.ofFn fun i => complexify (v (w i))).prod * W S)| :=
  ⟨_,_,frame_bound S _ _ left z hw⟩

end Fast.RawFrames
