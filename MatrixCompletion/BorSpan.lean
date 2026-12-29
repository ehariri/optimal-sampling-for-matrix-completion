import MatrixCompletion.BorSpanMass

/-! # Injectivity on an unresolved tangent subspace after D draws -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Module SampleReuse
variable {n m r D : ℕ} {M : Mat n m}

/-- The observed coordinates distinguish the directions of W. -/
def Observes (W : Submodule ℝ (Mat n m)) (Ω : Sample n m) : Prop :=
  ∀ Z ∈ W, (∀ e ∈ Ω, Z e.1 e.2 = 0) → Z = 0

/-- Directions remaining unseen after one observation. -/
private def residual (W : Submodule ℝ (Mat n m)) (e : Entry n m) :
    Submodule ℝ (Mat n m) where
  carrier := {Z | Z ∈ W ∧ Z e.1 e.2 = 0}
  zero_mem' := ⟨W.zero_mem,rfl⟩
  add_mem' := fun hx hy => ⟨W.add_mem hx.1 hy.1, by rw [Matrix.add_apply,hx.2,hy.2,zero_add]⟩
  smul_mem' := fun c _ hx => ⟨W.smul_mem c hx.1, by rw [Matrix.smul_apply,hx.2,smul_zero]⟩

private theorem residual_le (W : Submodule ℝ (Mat n m)) (e : Entry n m) :
    residual W e ≤ W := fun _ h => h.1

private theorem observes_cons (W : Submodule ℝ (Mat n m)) (e : Entry n m)
    (x : Fin D → Entry n m) (ok : Observes (residual W e) (univ.image x)) :
    Observes W (univ.image (Fin.cons e x)) := by
  intro Z hz unseen
  apply ok Z ⟨hz,unseen e (mem_image.mpr ⟨0,mem_univ _,by simp⟩)⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact unseen _ (mem_image.mpr ⟨i.succ,mem_univ _,by simp⟩)

private theorem step_probability {K : ℝ} (hk : 0 < K) (π : Law n m)
    (W : Submodule ℝ (Mat n m)) (dim : finrank ℝ W ≤ D+1)
    (room : ((D+1:ℕ):ℝ) ≤ K)
    (detect : (finrank ℝ W : ℝ) ≤ K * ∑ e, if detects W e then π.prob e else 0) :
    ((D+1:ℕ):ℝ) / K ≤ ∑ e, if finrank ℝ (residual W e) ≤ D then π.prob e else 0 := by
  rcases eq_or_lt_of_le dim with exactDim | slack
  · rw [exactDim] at detect
    refine ((div_le_iff₀' hk).mpr detect).trans (sum_le_sum fun e _ => ?_)
    by_cases hit : detects W e
    · obtain ⟨Z,mem,nz⟩ := hit
      have strict : residual W e < W := lt_of_le_not_ge (residual_le _ _)
        (fun back => nz (back mem).2)
      have gain := Submodule.finrank_lt_finrank_of_lt strict
      have fits : finrank ℝ (residual W e) ≤ D := by omega
      rw [if_pos ⟨Z,mem,nz⟩,if_pos fits]
    rw [if_neg hit]
    split
    · exact π.nonneg _
    · exact le_rfl
  · have fits e : finrank ℝ (residual W e) ≤ D :=
      (Submodule.finrank_mono (residual_le W e)).trans (Nat.le_of_lt_succ slack)
    simp only [fits, if_true, π.mass]
    exact (div_le_one hk).mpr room

/-- A subspace can start with fewer than D dimensions. Whenever there is
slack, an arbitrary next draw still leaves enough draws for the induction. -/
theorem observes_probability {K : ℝ} (hk : 0 < K) (π : Law n m)
    (T : Submodule ℝ (Mat n m))
    (detect : ∀ W : Submodule ℝ (Mat n m), W ≤ T →
      (finrank ℝ W : ℝ) ≤ K * ∑ e, if detects W e then π.prob e else 0)
    (W : Submodule ℝ (Mat n m)) (sub : W ≤ T)
    (dim : finrank ℝ W ≤ D) (room : (D:ℝ) ≤ K) :
    D.factorial / K^D ≤ ∑ x : Fin D → Entry n m,
      if Observes W (univ.image x) then ∏ i, π.prob (x i) else 0 := by
  induction D generalizing W with
  | zero =>
    have eq : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero dim)
    have full (Ω : Sample n m) : Observes W Ω := by
      intro Z h _
      rw [eq] at h
      exact h
    simp [full]
  | succ D ih =>
    have bound := step_probability hk π W dim room (detect W sub)
    let u := Fin.consEquiv (n:=D) (fun _ => Entry n m)
    rw [← u.sum_comp, Fintype.sum_prod_type]
    have avail : (D:ℝ) ≤ K := (Nat.cast_le.mpr (Nat.le_succ D)).trans room
    have fp : 0 < (D.factorial:ℝ) := by exact_mod_cast D.factorial_pos
    calc
      _ = ((D+1:ℕ):ℝ) / K * (D.factorial / K^D) := by
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        field_simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun e _ => ?_
        by_cases fits : finrank ℝ (residual W e) ≤ D
        · rw [if_pos fits]
          refine (mul_le_mul_of_nonneg_left
            (ih _ ((residual_le _ _).trans sub) fits avail) (π.nonneg e)).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          by_cases hit : Observes (residual W e) (univ.image x)
          · have observed : Observes W (univ.image (u (e,x))) := observes_cons W e x hit
            rw [if_pos hit, if_pos observed, Fin.prod_univ_succ]
            simp [u,Fin.consEquiv]
          rw [if_neg hit,mul_zero]
          exact ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl
        · rw [if_neg fits,zero_mul]
          exact sum_nonneg fun x _ => ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl

/-- The normalized sum of the row and column scores works for all tangent
subspaces of dimension at most D, simultaneously at each score profile. -/
theorem tangent_sample {z : Scores n m} (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hz : Realized r z) (room : (D:ℝ) ≤ 2 * (r * (n:ℝ))) :
    ∃ π : Law n m,
      (∀ e, π.prob e = (z.1 e.1 + z.2 e.2) / (r * ((n:ℝ)+m))) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
      ∀ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S → finrank ℝ W ≤ D →
        D.factorial / (2 * (r * (n:ℝ)))^D ≤ ∑ x : Fin D → Entry n m,
          if Observes W (univ.image x) then ∏ i, π.prob (x i) else 0 := by
  obtain ⟨π,eq,det⟩ := tangent_law hr hrm hmn hz
  have hn := hr.trans_le (hrm.trans hmn)
  exact ⟨π,eq,fun X S hs W sub dim =>
    observes_probability (by positivity) π (tangentSpace S) (det X S hs) W sub dim room⟩

end
end MatrixCompletion.Nonadaptive
