import MatrixCompletion.FrEntryUpBase
import MatrixCompletion.FrEntryUpCouple
import MatrixCompletion.HigherSuccessiveUpper

/-! # Transfer of Borel rules on ordered records to distinct entries

The fractional coupling preserves the full iid success on a successive
mask. For Bernoulli masks we retain either a single Poisson term or the
whole upper tail. The latter transfer loses a multiplicative factor only.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Sampling BorIID
variable {n m r k : ℕ} {α s t b : ℝ}

/-- A successive plan can simulate the ordered iid record conditionally
on its mask. In particular there is no additive error in success. -/
theorem FrIID.successive (h : FrIID n m r k α s) (hn : 0 < n) (hm : 0 < m) :
    FrBor .successive n m r α s (min (k:ℝ) ((n:ℝ)*m)) := by
  refine ⟨min k (n*m),fun u v su sv real => ?_⟩
  obtain ⟨p,A,ok⟩ := h u v su sv real
  obtain ⟨w,adm,dom⟩ := successive_dominates_iid hn hm p k
  have law := adm.isLaw
  let P (x : Record n m k) := ∏ i, p.prob (x i)
  have nn (x) : 0 ≤ P x := prod_nonneg fun _ _ => p.nonneg _
  let N (x : Record n m k) := (univ : Finset (Sample n m)).filter (fun Ω => univ.image x ⊆ Ω)
  have cut (S : Finset (Record n m k)) : ∑ x ∈ S, P x ≤ ∑ Ω ∈ S.biUnion N, w Ω := by
    let E (Ω : Sample n m) := ∃ x ∈ S, univ.image x ⊆ Ω
    have inc : Monotone E := by
      intro Ω T sub
      rintro ⟨x,hx,le⟩
      exact ⟨x,hx,le.trans sub⟩
    have eq : S.biUnion N = univ.filter E := by ext; simp [E,N]
    rw [eq,sum_filter]
    have domE := dom E inc
    unfold chance at domE
    refine le_trans ?_ (show _ ≤ _ by convert domE using 5)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => by split <;> first | exact nn x | exact le_rfl))
    refine sum_le_sum fun x hx => ?_
    split_ifs with yes
    · exact le_rfl
    · exact (yes ⟨x,hx,Subset.rfl⟩).elim
  obtain ⟨a,na,row,col,sub⟩ := fr_coupling N P w nn law.1 (iid_total _ _ p.mass) law.2
    (by intro S; convert cut S using 4)
  refine ⟨w,law,adm,by simpa using (fixed_cost law adm.fixed).le,
    Record n m k × Sample n m,inferInstance,Prod.snd,fun z => a z.1 z.2,
    fun _ => na _ _,?_,?_,fun z => (A z.1).restrict (univ.image z.1),?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [row]
    exact iid_total _ _ p.mass
  · intro E
    rw [Fintype.sum_prod_type,sum_comm (s := (univ : Finset (Record n m k)))]
    simp only [chance,← ite_sum_zero,col]
  intro X S hu hv
  refine (ok X S hu hv).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  change P x * _ ≤ _
  rw [← row x,sum_mul]
  refine sum_le_sum fun Ω _ => ?_
  by_cases ha : a x Ω = 0
  · simp only [ha,zero_mul,le_refl]
  · rw [(A x).restrict_success (mem_filter.mp (sub x Ω ha)).2 X]

open private bor_inclusion from MatrixCompletion.BorList in
private theorem fr_pois_transfer (h : FrIID n m r k α s) (hb : 0 ≤ b)
    (bound : ∀ (f : ℕ → ℝ) (a : ℝ), (∀ j, 0 ≤ f j) → (∀ j, k ≤ j → s ≤ f j) →
      HasSum (fun j => pois b j * f j) a → t ≤ a) :
    FrBor .bernoulli n m r α t b := by
  refine ⟨0,fun u v su sv real => ?_⟩
  obtain ⟨π,A,ok⟩ := h u v su sv real
  obtain ⟨law,ind,cost⟩ := bor_inclusion π.prob π.nonneg π.mass _ hb
  obtain ⟨p,nn,mass,avgTag⟩ := mix π k hb
  refine ⟨_,law,ind,cost,Tag n m k,inferInstance,Prod.snd,p,nn,mass,?_,rule A,?_⟩
  · intro E
    have a := avgTag (fun b => if E b.2 then 1 else 0)
    simp only [avg,tag,mul_ite,mul_one,mul_zero] at a
    exact (poissonized_iid _ π E).unique a
  intro X S hu hv
  refine bound _ _ ?_ ?_ (avgTag (reward A X))
  · intro j
    exact sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => π.nonneg _)
      ((rule A _).nonneg _ _)
  · intro j hj
    rw [avg_long π A X hj]
    exact ok X S hu hv

/-- Keep exactly k Poisson draws, with any nonnegative mean. -/
theorem FrIID.single (h : FrIID n m r k α s) (hb : 0 ≤ b) (ht : t ≤ pois b k * s) :
    FrBor .bernoulli n m r α t b := by
  refine fr_pois_transfer h hb (fun f a nn ok sum => ?_)
  exact ht.trans ((mul_le_mul_of_nonneg_left (ok k le_rfl) (pois_nonneg hb k)).trans
    (le_hasSum sum k fun j _ => mul_nonneg (pois_nonneg hb j) (nn j)))

/-- All sufficiently long records have the required prefix law. -/
theorem FrIID.bernoulli (h : FrIID n m r k α s) (hs : 0 < s)
    (ht : t ≤ (1 - Real.exp (-9*(k:ℝ))) * s) :
    FrBor .bernoulli n m r α t (16*(k:ℝ)) := by
  refine fr_pois_transfer h (by positivity) (fun f a nn ok sum => ?_)
  have div : HasSum (fun j => pois (16*k) j * (f j / s)) (a / s) := by
    simpa only [mul_div_assoc] using sum.div_const s
  exact ht.trans ((le_div_iff₀ hs).mp (short_tail k le_rfl
    (fun j => div_nonneg (nn j) hs.le) (fun j hj => (one_le_div hs).mpr (ok j hj)) div))

end
end MatrixCompletion.Nonadaptive
