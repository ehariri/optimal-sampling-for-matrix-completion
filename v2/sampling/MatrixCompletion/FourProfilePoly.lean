import MatrixCompletion.FrProjectObs

/-! # Degree-sixteen equation for a missing fourth coordinate

The squared products of a column with an orthogonal companion are
known functions of the missing entry. Eliminating the four signs gives
a polynomial whose leading term is nonzero when the missing row has
leverage strictly below one.
-/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Polynomial

private def elimFour {R : Type} [CommRing R] (a b c d : R) :=
  ((a+b-c-d)^2 - 4*a*b - 4*c*d)^2 - 64*a*b*c*d

private theorem zero_elim {a b c d : ℝ} (h : a+b+c+d = 0) :
    elimFour (a^2) (b^2) (c^2) (d^2) = 0 := by
  have e : a^2+b^2-c^2-d^2 = 2*(c*d-a*b) := by
    linear_combination (a+b-c-d)*h
  unfold elimFour
  rw [e]
  ring

private def knownPoly (S u a : ℝ) : ℝ[X] :=
  C (a^2) * (C u * (C S + X^2) - C (a^2))

private def hiddenPoly (S u : ℝ) : ℝ[X] :=
  X^2 * (C (u*S) + C (u-1)*X^2)

private theorem known_bound (S u a : ℝ) : (knownPoly S u a).natDegree ≤ 2 := by
  unfold knownPoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (natDegree_add_le ..).trans (by simp [natDegree_pow])

private theorem hidden_degree (S u : ℝ) (hu : u < 1) :
    (hiddenPoly S u).natDegree = 4 := by
  have x2 : (X^2 : ℝ[X]).natDegree = 2 := by simp [natDegree_pow]
  have h : (C (u-1)*X^2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_mul (C_ne_zero.mpr (sub_ne_zero.mpr hu.ne)) (pow_ne_zero _ X_ne_zero),
      natDegree_C,x2,zero_add]
  have d : (C (u*S) + C (u-1)*X^2 : ℝ[X]).natDegree = 2 :=
    (natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,h]; decide)).trans h
  unfold hiddenPoly
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (fun e => by rw [e,natDegree_zero] at d; omega),
      x2,d]

private theorem elim_degree {a b c d : ℝ[X]} (ha : a.natDegree ≤ 2)
    (hb : b.natDegree ≤ 2) (hc : c.natDegree ≤ 2) (hd : d.natDegree = 4) :
    (elimFour a b c d).natDegree = 16 := by
  have f : (a+b-c).natDegree ≤ 2 := (natDegree_sub_le ..).trans
    (max_le ((natDegree_add_le ..).trans (max_le ha hb)) hc)
  have g : ((a+b-c-d)^2).natDegree = 8 := by
    rw [natDegree_pow,natDegree_sub_eq_right_of_natDegree_lt (by omega),hd]
  have p : (4*a*b).natDegree ≤ 4 := by
    have u : ((4:ℝ[X])*a).natDegree ≤ 2 := natDegree_mul_le.trans (by simpa using ha)
    exact natDegree_mul_le.trans (add_le_add u hb)
  have q : (4*c*d).natDegree ≤ 6 := by
    have u : ((4:ℝ[X])*c).natDegree ≤ 2 := natDegree_mul_le.trans (by simpa using hc)
    exact natDegree_mul_le.trans (add_le_add u hd.le)
  have h : (((a+b-c-d)^2 - 4*a*b - 4*c*d)^2).natDegree = 16 := by
    have e := natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt p
      (show 4 < ((a+b-c-d)^2).natDegree by omega))
    rw [natDegree_pow,natDegree_sub_eq_left_of_natDegree_lt (by omega),e,g]
  have r : (64*a*b*c*d).natDegree ≤ 10 := by
    have u : ((64:ℝ[X])*a).natDegree ≤ 2 :=
      natDegree_mul_le.trans (by simpa using ha)
    have v : (64*a*b).natDegree ≤ 4 := natDegree_mul_le.trans (add_le_add u hb)
    have w : (64*a*b*c).natDegree ≤ 6 := natDegree_mul_le.trans (add_le_add v hc)
    exact natDegree_mul_le.trans (add_le_add w hd.le)
  exact (natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt r
    (show 10 < (((a+b-c-d)^2 - 4*a*b - 4*c*d)^2).natDegree by omega))).trans h

/-- Candidate set for the fourth entry of a column on any score profile.
The first three entries need not be nonzero. -/
theorem fourth_candidates (u v w s a b c : ℝ) (hs : s < 1) :
    ∃ D : Finset ℝ, D.card ≤ 16 ∧
      ∀ x t p q r z : ℝ, t = a^2+b^2+c^2+x^2 →
        p+q+r+z = 0 → p^2 = a^2*(u*t-a^2) → q^2 = b^2*(v*t-b^2) →
        r^2 = c^2*(w*t-c^2) → z^2 = x^2*(s*t-x^2) → x ∈ D := by
  let S := a^2+b^2+c^2
  let P := elimFour (knownPoly S u a) (knownPoly S v b) (knownPoly S w c) (hiddenPoly S s)
  have deg : P.natDegree = 16 :=
    elim_degree (known_bound ..) (known_bound ..) (known_bound ..) (hidden_degree _ _ hs)
  have nz : P ≠ 0 := fun e => by rw [e,natDegree_zero] at deg; omega
  refine ⟨P.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans deg.le),?_⟩
  intro x t p q r z et ez ep eq er ex
  rw [Multiset.mem_toFinset,mem_roots nz]
  have h := zero_elim ez
  rw [ep,eq,er,ex] at h
  have e : s*t-x^2 = s*S + (s-1)*x^2 := by unfold S; rw [et]; ring
  rw [e,et] at h
  change eval x P = 0
  simpa [P,elimFour,knownPoly,hiddenPoly,S] using h

end
end MatrixCompletion.Nonadaptive.Four
