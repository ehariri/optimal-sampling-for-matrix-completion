import MatrixCompletion.HigherDet

/-! # Rank-two ambiguity on a rectangle missed by a deterministic mask -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage Minimax
variable {n m g h : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}
  {δ : ℝ} {Ω : Sample n m}

theorem two_floor (hg : 0 < g) (hh : 0 < h)
    (cs : S.card = 2*g) (ct : T.card = 2*h) (hn : n < S.card+2)
    (hu : δ < 1) (ok : Solves 2 δ (rowScores S g,rowScores T h) (point Ω)) :
    g ≤ Ω.card ∧ n ≤ 3*Ω.card := by
  have few : (S \ Ω.image Prod.fst).card < 2 := by
    by_contra! many
    refine two_impossible le_rfl hg hh cs ct hu ok
      ⟨_,sdiff_subset,many,fun i hi => ?_⟩
    have z : observed Ω {i} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨x,hx,_⟩ := mem_image.mp hj
      exact (mem_sdiff.mp hi).2
        (mem_image.mpr ⟨x,(mem_filter.mp hx).1,mem_singleton.mp (mem_filter.mp hx).2⟩)
    simp [z,ct]
  have := le_card_sdiff (Ω.image Prod.fst) S
  have sz := card_image_le (f := Prod.fst) (s := Ω)
  omega

/-- Distinct assignments to the hidden row signs give the same data. -/
theorem signs (hg : 0 < g) (hh : 0 < h)
    (cs : S.card = 2*g) (ct : T.card = 2*h)
    (ok : Solves 2 δ (rowScores S g,rowScores T h) (point Ω))
    (A : Finset (Fin n)) (B : Finset (Fin m)) (sa : A ⊆ S) (sb : B ⊆ T)
    (ca : A.card ≤ g) (cb : h ≤ B.card)
    (miss : ∀ i ∈ A, ∀ j ∈ B, (i,j) ∉ Ω) :
    (1-δ)*(2:ℝ)^A.card ≤ 1 := by
  let D := ({1} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin g))
  have fit : D.card ≤ (S \ A).card := by
    rw [card_sdiff_of_subset sa,cs]
    simp only [D,card_product,card_singleton,one_mul,card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu⟩ := place cs D (S \ A) sdiff_subset fit
  obtain ⟨v,hv⟩ := place ct (({0} : Finset (Fin 2)) ×ˢ (univ : Finset (Fin h)))
    B sb (by simpa using cb)
  let U := base u
  let V := base v
  have gv : V.transpose * V = 1 := base_gram v hh
  have hidden (i) (hi : i ∈ A) : U i 1 = 0 := by
    apply base_zero
    intro k eq
    exact (mem_sdiff.mp (hu (1,k) (by simp [D]))).2 (eq.symm ▸ hi)
  have nonzero (i) (hi : i ∈ A) : U i 0 ≠ 0 := by
    have en : energy U i = 1/(g:ℝ) := by
      rw [base_energy,rowScores,if_pos (sa hi)]
    simp only [energy,Fin.sum_univ_two,hidden i hi,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero] at en
    intro eq
    rw [eq] at en
    have p : 0 < 1/(g:ℝ) := by positivity
    nlinarith
  let eps (c : ↥A → Bool) (i : Fin n) : ℝ :=
    if hi : i ∈ A then (if c ⟨i,hi⟩ then -1 else 1) else 1
  have sq (c i) : eps c i ^ 2 = 1 := by unfold eps; split_ifs <;> norm_num
  let W (c : ↥A → Bool) : Mat n 2 := fun i j => eps c i * U i j
  let F (c) := W c * V.transpose
  have gram (c) : (W c).transpose * W c = 1 := by
    refine Eq.trans ?_ (base_gram u hg)
    ext a b
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    refine sum_congr rfl fun i _ => ?_
    change eps c i * U i a * (eps c i * U i b) = U i a * U i b
    linear_combination (U i a * U i b) * sq c i
  have inj : Function.Injective F := by
    intro c d eq
    have eq' : W c = W d := by
      have h := congrArg (fun X => X * V) eq
      simpa [F,Matrix.mul_assoc,gv] using h
    funext i
    have ev : eps c i.val = eps d i.val :=
      mul_right_cancel₀ (nonzero _ i.property) (congrFun (congrFun eq' i.val) 0)
    simp only [eps,dif_pos i.property] at ev
    change (if c i then (-1:ℝ) else 1) = (if d i then -1 else 1) at ev
    cases hc : c i <;> cases hd : d i <;> first | rfl | norm_num [hc,hd] at ev
  have good (c) : ∃ P : CompactSVD (F c) 2, scores P = (rowScores S g,rowScores T h) := by
    let P : CompactSVD (F c) 2 :=
      ⟨W c,V,fun _ => 1,gram c,gv,fun _ => one_pos,by simp [F]⟩
    refine ⟨P,Prod.ext ?_ (funext (base_energy v))⟩
    funext i
    change energy (W c) i = _
    simpa only [energy,W,mul_pow,sq,one_mul] using base_energy u i
  have same (c d) : sampleProj Ω (F c) = sampleProj Ω (F d) := by
    ext i j
    by_cases he : (i,j) ∈ Ω
    · by_cases hi : i ∈ A
      · have hz : V j 0 = 0 := by
          apply base_zero
          intro k eq
          exact miss i hi j (eq ▸ hv (0,k) (by simp)) he
        simp [sampleProj,F,Matrix.mul_apply,Fin.sum_univ_two,W,hz,hidden i hi]
      simp [sampleProj,F,Matrix.mul_apply,W,eps,hi]
    simp [sampleProj,he]
  simpa using ambiguity ok univ F inj (fun c _ => good c) same

theorem count_bound (hu : δ < 1) {a : ℕ} (h : (1-δ)*(2:ℝ)^a ≤ 1) :
    (a:ℝ) ≤ 2*(1-Real.log (1-δ)) := by
  have p := sub_pos.mpr hu
  have l := Real.log_le_log (by positivity : 0 < (1-δ)*(2:ℝ)^a) h
  rw [Real.log_mul p.ne' (by norm_num),Real.log_pow,Real.log_one] at l
  linarith only [l,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) a),Nat.cast_nonneg (α := ℝ) a]

end
end MatrixCompletion.Nonadaptive.HigherDet
