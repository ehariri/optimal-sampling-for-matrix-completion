import MatrixCompletion.NAOneMiss

/-! # A lower bound for iid designs without exact scores

The design may depend on the dimensions, rank, coherence parameter and error
target. Its entry law is fixed before the matrix is chosen. Cyclic shifts of
the rectangular family give a small average sampling mass on the disjoint
sets of entries where the input can change.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Minimax Leverage Classical

variable {n m r k : ℕ} {μ δ : ℝ}

open private permuted_gram from MatrixCompletion.LevPermute in
/-- Move both the entries of the inputs and the hiding sets by the same
row and column permutations. The frames retain their original leverages
up to reordering. -/
private def hiddenPerm (F : HiddenFamily n m r μ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : HiddenFamily n m r μ := by
  let f := (σ.prodCongr τ).toEmbedding
  refine ⟨⟨F.k,fun i => (F.cells i).map f,F.states,F.count,F.inhabited,
    fun b => (F.matrix b).submatrix σ.symm τ.symm,F.flip,?_,?_,?_⟩,?_,?_,F.many⟩
  · intro i b eq
    apply F.ne i b
    ext x y
    simpa using congrFun (congrFun eq (σ x)) (τ y)
  · rintro i b ⟨x,y⟩ out
    apply F.same i b (σ.symm x, τ.symm y)
    intro h
    apply out
    refine mem_map.mpr ⟨_,h,?_⟩
    exact (σ.prodCongr τ).apply_symm_apply (x,y)
  · intro i j ne
    exact (Finset.disjoint_map f).mpr (F.disj i j ne)
  · intro b
    obtain ⟨S,hi,unit⟩ := F.admissible b
    have recn : (F.matrix b).submatrix σ.symm τ.symm =
        S.U.submatrix σ.symm id * Matrix.diagonal S.σ * (S.V.submatrix τ.symm id).transpose := by
      conv_lhs => rw [S.reconstruct]
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.transpose_submatrix]
    exact ⟨⟨_,_,S.σ,permuted_gram _ S.orthU σ.symm,permuted_gram _ S.orthV τ.symm,
      S.positive,recn⟩,⟨fun i => hi.1 (σ.symm i),fun i => hi.2 (τ.symm i)⟩,unit⟩
  · intro i
    rw [card_map]
    exact F.size i

open scoped Fin.CommRing in
private theorem hidden_shift (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ)
    (p : Law n m) :
    ∃ F : HiddenFamily n m r μ, (∑ i, ∑ e ∈ F.cells i, p.prob e) ≤
      (F.k : ℝ) * (4 / (min (μ*r) (m:ℝ) * n)) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨F⟩ := rectangular_family hr (hrm.trans hmn) hrm hμ
  let mass (t : Entry n m) := ∑ i, ∑ e ∈ F.cells i, p.prob (t + e)
  have total : ∑ t, mass t = ∑ i, ((F.cells i).card : ℝ) := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    have one (e : Entry n m) : ∑ t, p.prob (t + e) = 1 :=
      (Equiv.sum_comp (Equiv.addRight e) p.prob).trans p.mass
    simp [one]
  let target := (F.k : ℝ) * (4 / (min (μ*r) (m:ℝ) * n))
  have avg : ∑ t, mass t ≤ ∑ _t : Entry n m, target := by
    rw [total]
    calc
      _ ≤ ∑ _i : Fin F.k, 4 * (m:ℝ) / min (μ*r) (m:ℝ) :=
        sum_le_sum fun i _ => by simpa only [min_eq_right hmn] using F.size i
      _ = _ := by
        rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
          show Fintype.card (Entry n m) = n*m by simp [Entry],
          nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
        unfold target
        have h : 0 < min (μ*r) (m:ℝ) := by positivity
        field_simp
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨hiddenPerm F (Equiv.addLeft t.1) (Equiv.addLeft t.2),?_⟩
  change (∑ i, ∑ e ∈ (F.cells i).map
    ((Equiv.addLeft t.1).prodCongr (Equiv.addLeft t.2)).toEmbedding, p.prob e) ≤ target
  simp_rw [sum_map]
  exact ht

open private mean_power miss_count from MatrixCompletion.LevMean in
open private miss_cost from MatrixCompletion.NAOneMiss in
private theorem hidden_hit {K : ℕ} {R : ℝ} (B : Fin K → Sample n m)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (many : max n m ≤ 4*K)
    (hn : 1 < n) (hR : 8 ≤ R) (limit : (n:ℝ)+m ≤ 2*R)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (small : (k:ℝ) ≤ R * Real.log (((n:ℝ)+m)/δ) / 2^11)
    (p : Law n m) (avg : (∑ i, ∑ e ∈ B i, p.prob e) ≤ (K:ℝ) * (4/R)) :
    (∑ x : Fin k → Entry n m, if hitsAll B (univ.image x) then
      ∏ t, p.prob (x t) else 0) < 1 - 2*δ := by
  let q (i : Fin K) := ∑ e ∈ B i, p.prob e
  have nn (i) : 0 ≤ q i := sum_nonneg fun e _ => p.nonneg e
  have le (i) : q i ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
    p.nonneg e).trans p.mass.le
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have kp : (0:ℝ) < K := by linarith only [hK]
  have pos : (0:ℝ) < (n:ℝ)+m := by exact_mod_cast (show 0 < n+m by omega)
  by_cases low : (k:ℝ) ≤ R * Real.log ((n:ℝ)+m) / 1024
  · have dims : (n:ℝ)+m ≤ 8*K := by exact_mod_cast (show n+m ≤ 8*K by omega)
    have mean : (1:ℝ)/2 ≤ ∑ i, (1 - q i)^k := by
      refine le_trans (miss_count hK pos dims limit ?_ ?_ low) (mean_power kp q le)
      · exact div_nonneg (sum_nonneg (fun i _ => nn i)) kp.le
      · rw [div_le_iff₀ kp,mul_comm]
        exact avg
    exact lt_of_le_of_lt (hit_bound p.prob p.nonneg p.mass B disj mean) (by linarith only [hd])
  haveI : NeZero K := ⟨by omega⟩
  have bound : (∑ i, q i) ≤ ∑ _ : Fin K, 4/R := by simpa [q] using avg
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty bound
  have pr : 0 < R := by linarith only [hR]
  have half := hi.trans ((div_le_iff₀ pr).mpr (by linarith only [hR]) : 4/R ≤ 1/2)
  have rate : (k:ℝ) ≤ R * (-Real.log δ) / 16 := by
    rw [Real.log_div pos.ne' hp.ne'] at small
    linarith only [low,small,Nat.cast_nonneg (α := ℝ) k]
  have miss := miss_cost hp hd pr (nn i) half hi rate
  refine lt_of_le_of_lt ?_ (sub_lt_sub_left miss 1)
  apply le_sub_iff_add_le.mpr
  unfold q
  rw [← iid_miss k p.prob p.mass, ← sum_add_distrib]
  refine le_trans ?_ (iid_total k p.prob p.mass).le
  refine sum_le_sum fun x _ => ?_
  by_cases h : hitsAll B (univ.image x)
  · rw [if_pos h, if_neg (show ¬ Disjoint (univ.image x) (B i) from fun a => h ⟨i,a⟩), add_zero]
  rw [if_neg h, zero_add]
  split
  · exact le_rfl
  exact prod_nonneg fun _ _ => p.nonneg _

/-- For any iid law and ordered decoder fixed over the entire incoherence
class, the error on a particular admissible input exceeds δ. This includes
rank one when the longer dimension has at least two entries. -/
theorem hidden_iid_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (hμ : 1 ≤ μ) (hp : 0 < δ) (hd : δ ≤ 1/10)
    (small : (k:ℝ) ≤ min (μ*r) (m:ℝ) * n * Real.log (((n:ℝ)+m)/δ) / 2^11)
    (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m) :
    ∃ X : Mat n m, ∃ S : CompactSVD X r, Incoherent S μ ∧ (∀ j, S.σ j = 1) ∧
      δ < rectRecordRisk univ (fun x => univ.image x) (fun x => ∏ t, p.prob (x t)) A X := by
  let R := min (μ*r) (m:ℝ) * n
  have one : (1:ℝ) ≤ min (μ*r) (m:ℝ) :=
    le_min (one_le_mul_of_one_le_of_one_le hμ (by exact_mod_cast hr))
      (by exact_mod_cast hr.trans_le hrm)
  have limit : (n:ℝ)+m ≤ 2*R := by
    have nr : (n:ℝ) ≤ R := le_mul_of_one_le_left (by positivity) one
    linarith only [nr, (show (m:ℝ) ≤ n by exact_mod_cast hmn)]
  by_cases big : 8 ≤ R
  · obtain ⟨F,avg⟩ := hidden_shift hr hrm hmn hμ p
    have hit := hidden_hit F.cells F.disj F.many hn big limit hp hd small p avg
    obtain ⟨b,bad⟩ := rect_records F.toPairedInputs (univ : Finset (Fin k → Entry n m))
      (fun x => univ.image x) (fun x => ∏ t, p.prob (x t))
      (fun x _ => prod_nonneg fun t _ => p.nonneg (x t)) (iid_total k p.prob p.mass)
      _ rfl A
    obtain ⟨S,inc,unit⟩ := F.admissible b
    exact ⟨_,S,inc,unit,lt_of_lt_of_le (by linarith only [hit]) bad⟩
  -- In small dimensions the flat row-sign construction suffices.
  have cost : (k:ℝ) ≤ ↑(r*n)*(-Real.log δ)/16 := by
    have pos : (0:ℝ) < (n:ℝ)+m := by exact_mod_cast (show 0 < n+m by omega)
    have lg : Real.log ((n:ℝ)+m) ≤ 15 :=
      by linarith only [Real.log_le_sub_one_of_pos pos,limit,big]
    have q : 9/10 ≤ -Real.log δ := by linarith only [Real.log_le_sub_one_of_pos hp,hd]
    have two : (2:ℝ) ≤ ↑(r*n) := by
      exact_mod_cast (show 2 ≤ r*n from (show 2 ≤ n from hn).trans (Nat.le_mul_of_pos_left _ hr))
    have le : R * Real.log (((n:ℝ)+m)/δ) ≤ 8 * (15 - Real.log δ) := by
      rw [Real.log_div pos.ne' hp.ne']
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right lg _) (by linarith only [limit,pos] : 0 ≤ R)).trans
        (mul_le_mul_of_nonneg_right (le_of_not_ge big) (by linarith only [q]))
    change (k:ℝ) ≤ R * Real.log (((n:ℝ)+m)/δ) / 2^11 at small
    linarith only [small,le,q,mul_le_mul_of_nonneg_right two (by linarith only [q] : 0 ≤ -Real.log δ)]
  obtain ⟨X,S,eq,unit,bad⟩ := iid_one_miss hr hrm hmn hn hp hd cost (fun _ => p) (fun _ => A)
  refine ⟨X,S,?_,unit,bad⟩
  constructor
  · intro i
    have row := congrFun (congrArg Prod.fst eq) i
    exact row.le.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hμ) (by positivity))
  · intro j
    have col := congrFun (congrArg Prod.snd eq) j
    exact col.le.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hμ) (by positivity))

end
end MatrixCompletion.Nonadaptive
