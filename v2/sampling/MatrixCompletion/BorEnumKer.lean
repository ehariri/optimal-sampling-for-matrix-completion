import MatrixCompletion.BorEnumSystem

/-! # The derivative kernel of the dual-frame chart equations -/

namespace MatrixCompletion.Nonadaptive.BorCoord
noncomputable section
open Classical Leverage

variable {n m r : ℕ}
  {I : Fin r ↪ Fin n} {K : Fin r ↪ Fin m}
  {a : Fin n → Fin (r+1)} {b : Fin m → Fin (r+1)}
  {z : Scores n m} {Ω : Sample n m}

/-- Derivative along a line, entry by entry. -/
private def Along (P : ℝ → Mat n m) (H : Mat n m) : Prop :=
  ∀ i j, HasDerivAt (fun t => P t i j) (H i j) 0

private theorem Along.transpose {P : ℝ → Mat n m} {H : Mat n m}
    (hp : Along P H) : Along (fun t => (P t).transpose) H.transpose :=
  fun i j => hp j i

private theorem Along.mul {P : ℝ → Mat n r} {Q : ℝ → Mat r m} {H : Mat n r} {J : Mat r m}
    (hp : Along P H) (hq : Along Q J) :
    Along (fun t => P t * Q t) (H * Q 0 + P 0 * J) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hp i k).fun_mul (hq k j)

private theorem Along.observed {P : ℝ → Mat n m} {H : Mat n m}
    (hp : Along P H) (Ω : Sample n m) : Along (fun t => sampleProj Ω (P t)) (sampleProj Ω H) := by
  intro i j
  by_cases mem : (i,j) ∈ Ω
  · simpa only [sampleProj,if_pos mem] using hp i j
  · simp only [sampleProj,if_neg mem]
    exact hasDerivAt_const _ _

private theorem Along.equations (I : Fin r ↪ Fin n) (a : Fin n → Fin (r+1))
    {P Q : ℝ → Mat n r} {H J : Mat n r} (hp : Along P H) (hq : Along Q J) :
    HasDerivAt (fun t => side I a (P t) ((Q t).transpose * P t) (P t * (Q t).transpose))
      (side I a H (J.transpose * P 0 + (Q 0).transpose * H)
        (H * (Q 0).transpose + P 0 * J.transpose)) 0 := by
  have gram := hq.transpose.mul hp
  have proj := hp.mul hq.transpose
  apply hasDerivAt_pi.mpr
  rintro (e | e | e | e | e)
  · exact hp (I e.1) e.2
  · exact gram e.1 e.2
  · exact (proj e.2 e.1).sub (proj e.1 e.2)
  · exact proj e e
  · by_cases active : a e.1 ≠ 0 ∧ a e.1 = a e.2
    · simp only [side,Sum.elim_inr,if_pos active]
      exact hasDerivAt_const _ _
    · simpa only [side,Sum.elim_inr,if_neg active] using proj e.1 e.2

private theorem ker_of_zero {P Q H J : Mat n r}
    (zero : side I a H (J.transpose * P + Q.transpose * H)
      (H * Q.transpose + P * J.transpose) = 0) : SideKer I a P Q H J := by
  constructor
  · exact Matrix.ext fun i j => congrFun zero (.inl (i,j))
  · exact Matrix.ext fun i j => congrFun zero (.inr (.inl (i,j)))
  · exact Matrix.ext fun i j => sub_eq_zero.mp (congrFun zero (.inr (.inr (.inl (i,j)))))
  · exact fun i => congrFun zero (.inr (.inr (.inr (.inl i))))
  · intro i j nz
    by_contra bad
    have h := congrFun zero (.inr (.inr (.inr (.inr (i,j)))))
    exact nz (by simpa only [side,Sum.elim_inr,if_neg bad,Pi.zero_apply] using h)

/-- The kernel of the full derivative satisfies both frame linearizations
and the linearized observations. The direction h is in the original chart
coordinates, including the two independently parametrized dual frames. -/
theorem chart_ker {x h : Ix n m r → ℝ}
    (zero : fderiv ℝ (chart I K a b z Ω).system x h = 0) :
    SideKer I a (A x) (B x) (A h) (B h) ∧ SideKer K b (U x) (V x) (U h) (V h) ∧
    sampleProj Ω (A h*C x*(U x).transpose + A x*C h*(U x).transpose +
      A x*C x*(U h).transpose) = 0 := by
  let line := fun t : ℝ => x + t • h
  have origin : line 0 = x := by simp [line]
  have tangent : HasDerivAt line h 0 := by
    simpa only [line,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x)
  have hd := ((chart I K a b z Ω).smooth.hasStrictFDerivAt (x:=line 0) le_rfl).hasFDerivAt
  have chain := hd.comp_hasDerivAt 0 tangent
  rw [origin,zero] at chain
  have van (e) := hasDerivAt_pi.mp chain e
  have entry := hasDerivAt_pi.mp tangent
  have ha : Along (fun t => A (line t)) (A h) := fun i j => entry (.inl (i,j))
  have hb : Along (fun t => B (line t)) (B h) := fun i j => entry (.inr (.inl (i,j)))
  have hu : Along (fun t => U (line t)) (U h) := fun i j => entry (.inr (.inr (.inl (i,j))))
  have hv : Along (fun t => V (line t)) (V h) := fun i j => entry (.inr (.inr (.inr (.inl (i,j)))))
  have hc : Along (fun t => C (line t)) (C h) := fun i j => entry (.inr (.inr (.inr (.inr (i,j)))))
  have left := Along.equations I a ha hb
  have right := Along.equations K b hu hv
  have obs := ((ha.mul hc).mul hu.transpose).observed Ω
  simp only [origin,Matrix.add_mul] at left right obs
  refine ⟨ker_of_zero ?_,ker_of_zero ?_,?_⟩
  · exact funext fun e => (hasDerivAt_pi.mp left e).unique (van (.inl e))
  · exact funext fun e => (hasDerivAt_pi.mp right e).unique (van (.inr (.inl e)))
  · exact Matrix.ext fun i j => (obs i j).unique (van (.inr (.inr (i,j))))

end
end MatrixCompletion.Nonadaptive.BorCoord
