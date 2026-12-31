import MatrixCompletion.HigherFixedFrame
import MatrixCompletion.BorSpanLists

/-! # The first batch observes all directions of a tangent subspace -/
namespace MatrixCompletion.Nonadaptive.Entropy
noncomputable section
open Finset Classical Leverage Module SampleReuse Minimax
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r D k : ℕ} {R a : ℝ}

private def unseen (W : Submodule ℝ (Mat n m)) (k : ℕ) (x : Fin k → Entry n m) :
    Submodule ℝ (Mat n m) where
  carrier := {Z | Z ∈ W ∧ ∀ j, Z (x j).1 (x j).2 = 0}
  zero_mem' := ⟨W.zero_mem,fun _ => rfl⟩
  add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1,
    fun i => by rw [Matrix.add_apply,ha.2 i,hb.2 i,zero_add]⟩
  smul_mem' := fun c _ ha => ⟨W.smul_mem c ha.1,
    fun i => by rw [Matrix.smul_apply,ha.2 i,smul_zero]⟩

private theorem unseen_cons (W : Submodule ℝ (Mat n m)) (x : Fin k → Entry n m)
    (i : Entry n m) : unseen W (k+1) (Fin.cons i x) ≤ unseen W k x := by
  intro Z hz
  exact ⟨hz.1, fun j => by simpa using hz.2 j.succ⟩

theorem first_probability (hr : 0 < r) (hrR : (r:ℝ) = 2*R)
    (ha : 0 < a) (hu : a ≤ R)
    (hk : 2*R * (8 + Real.log (R/a)) ≤ k) (π : Law n m)
    (W : Submodule ℝ (Mat n m)) (dim : finrank ℝ W ≤ r)
    (detect : ∀ V : Submodule ℝ (Mat n m), V ≤ W →
      (finrank ℝ V:ℝ) ≤ 2*R * ∑ e, if detects V e then π.prob e else 0) :
    Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
      if Observes W (univ.image x) then ∏ i, π.prob (x i) else 0 := by
  have rp : 0 < R := ha.trans_le hu
  have size : 2*R * (3 + max 0 (Real.log ((r:ℝ)/(a/4)))) ≤ k := by
    rw [hrR,show 2*R/(a/4) = 8*(R/a) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have l := Real.log_nonneg ((one_le_div ha).mpr hu)
    have e : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (3:ℝ) = (3:ℕ)*1 by norm_num,
        Real.exp_nat_mul]
      exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk
    rw [← le_sub_iff_add_le']
    exact max_le (by linarith) (by linarith)
  have init := draw_cover_size hr hrR.le (by positivity : 0 < a/4) size
  rw [show -(a/4)/2 = -a/8 by ring] at init
  let d := fun k x => finrank ℝ (unseen W k x)
  have down (k : ℕ) (x : Fin k → Entry n m) :
      (d k x:ℝ)/(2*R) ≤ ∑ i, if d (k+1) (Fin.cons i x) < d k x then π.prob i else 0 := by
    have h := detect (unseen W k x) (fun _ hu => hu.1)
    refine ((div_le_iff₀' (by positivity : 0 < 2*R)).mpr h).trans (sum_le_sum fun i _ => ?_)
    by_cases hit : detects (unseen W k x) i
    · obtain ⟨Z,hz,ne⟩ := hit
      have strict : unseen W (k+1) (Fin.cons i x) < unseen W k x := by
        refine lt_of_le_not_ge (unseen_cons W x i) (fun back => ne ?_)
        simpa using (back hz).2 0
      rw [if_pos ⟨Z,hz,ne⟩,if_pos (show d _ _ < d _ _ from
        Submodule.finrank_lt_finrank_of_lt strict)]
    rw [if_neg hit]
    exact ite_nonneg (π.nonneg _) le_rfl
  have prob := draw_cover (by positivity : 0 < 2*R) π.nonneg π.mass d r
    (fun x => (Submodule.finrank_mono (show unseen W 0 x ≤ W from fun _ h => h.1)).trans dim)
    (fun _ x i => Submodule.finrank_mono (unseen_cons W x i)) down k
  refine init.trans (prob.trans (sum_le_sum fun x _ => ?_))
  by_cases ok : d k x = 0
  · have zero : unseen W k x = ⊥ := Submodule.finrank_eq_zero.mp ok
    have obs : Observes W (univ.image x) := by
      intro Z hz miss
      have mem : Z ∈ unseen W k x := ⟨hz,fun i => miss (x i) (mem_image_of_mem _ (mem_univ i))⟩
      rwa [zero,Submodule.mem_bot] at mem
    rw [if_pos ok,if_pos obs]
  rw [if_neg ok]
  exact ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl

theorem tangent_batch {z : Scores n m} (h : BorTangentLists n m r D 14)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hz : Realized r z)
    (hD : (D:ℝ) ≤ 2*(r*(n:ℝ))) (ha : 0 < a) (hu : a ≤ r*(n:ℝ))
    (hk : 2*(r*(n:ℝ)) * (8 + Real.log ((r*(n:ℝ))/a)) ≤ k) :
    ∃ (π : Law n m) (N : ℕ), 0 < N ∧ (N:ℝ) ≤ Real.exp (14 * (r*(n:ℝ))) ∧
      (∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ 2*(r*(n:ℝ)) * π.prob e) ∧
      ∃ F : Sample n m → Fin N → Mat n m → Mat n m, (∀ Ω i, Measurable (F Ω i)) ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
            if ∃ i, F (univ.image x) i (sampleProj (univ.image x) X) = X
            then ∏ t, π.prob (x t) else 0 := by
  obtain ⟨π,eq,det⟩ := tangent_law hr hrm hmn hz
  obtain ⟨N,hN,cap,F,meas,cover⟩ := h z hz
  have hn := hr.trans_le (hrm.trans hmn)
  refine ⟨π,N,hN,cap,?_,F,meas,fun X S hs => ?_⟩
  · intro e
    have rp : 0 < (r:ℝ)*((n:ℝ)+m) := by positivity
    have bound : (r:ℝ)*((n:ℝ)+m) ≤ 2*(r*(n:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hmn)
        (Nat.cast_nonneg (α:=ℝ) r)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right bound (π.nonneg e))
    rw [eq,mul_div_cancel₀ _ rp.ne']
  obtain ⟨W,sub,dim,ok⟩ := cover X S hs
  have bound : D ≤ 2*(r*n) := by exact_mod_cast hD
  have p := first_probability (show 0 < 2*(r*n) by positivity)
    (by push_cast; rfl : ((2*(r*n):ℕ):ℝ) = 2*(r*(n:ℝ))) ha hu hk π W
    (dim.trans bound) (fun V le => det X S hs V (le.trans sub))
  refine p.trans (sum_le_sum fun x _ => ?_)
  by_cases full : Observes W (univ.image x)
  · rw [if_pos full,if_pos (ok _ ((observes_iff_injOn _ _).mp full))]
  rw [if_neg full]
  exact ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl

end
end MatrixCompletion.Nonadaptive.Entropy
