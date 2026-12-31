import MatrixCompletion.BorList
import MatrixCompletion.BorShort
import MatrixCompletion.NAConfidence
import MatrixCompletion.LevPlan

/-! # Conditional simulation of ordered records

Poissonize the record length, retaining its range and, when available,
its first k draws. This pair is a finite record. Its range has independent
inclusions. The original Markov kernel is applied to the projection onto
the prefix, so it retains its measurability and its success on every target.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Sampling

variable {n m r k : ℕ} {s t : ℝ}

namespace BorIID

abbrev Record (n m k : ℕ) := Fin k → Entry n m
abbrev Tag (n m k : ℕ) := Option (Record n m k) × Sample n m

def tag (k : ℕ) {j : ℕ} (x : Record n m j) : Tag n m k :=
  (if h : k ≤ j then some (fun i => x (Fin.castLE h i)) else none, univ.image x)

def rule (A : Record n m k → BorRule n m) (b : Tag n m k) : BorRule n m :=
  match b.1 with
  | some x => (A x).restrict (univ.image x)
  | none => copyRule n m

def avg (π : Law n m) (j : ℕ) (f : Record n m j → ℝ) : ℝ :=
  ∑ x, (∏ i, π.prob (x i)) * f x

def reward (A : Record n m k → BorRule n m) (X : Mat n m) (b : Tag n m k) : ℝ :=
  (rule A b).success b.2 X

theorem reward_append (A : Record n m k → BorRule n m) (X : Mat n m)
    (x : Record n m k) {l : ℕ} (y : Record n m l) :
    reward A X (tag k (Fin.append x y)) = (A x).success (univ.image x) X := by
  have sub : univ.image x ⊆ univ.image (Fin.append x y) := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨Fin.castAdd l i,mem_univ _,by simp⟩
  have hk : k ≤ k+l := Nat.le_add_right k l
  have eq : (fun i => Fin.append x y (Fin.castLE hk i)) = x := by
    funext i
    change Fin.append x y (Fin.castAdd l i) = _
    simp
  simp only [reward,rule,tag,dif_pos hk,eq]
  exact (A x).restrict_success sub X

theorem avg_long (π : Law n m) (A : Record n m k → BorRule n m)
    (X : Mat n m) {j : ℕ} (hj : k ≤ j) :
    avg π j (fun x => reward A X (tag k x)) =
      avg π k (fun x => (A x).success (univ.image x) X) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold avg
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Entry n m) k l), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← one_mul ((∏ i, π.prob (x i)) * _), ← iid_total l π.prob π.mass, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  change (∏ i, π.prob (Fin.append x y i)) * reward A X (tag k (Fin.append x y)) = _
  rw [reward_append, Fin.prod_univ_add]
  simp
  ring


/-- Mixing over the unbounded count leaves finitely many public records. -/
theorem mix (π : Law n m) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ p : Tag n m k → ℝ, (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧
      ∀ f : Tag n m k → ℝ,
        HasSum (fun j => pois a j * avg π j (fun x => f (tag k x)))
          (∑ b, p b * f b) := by
  let g (j : ℕ) (b : Tag n m k) :=
    ∑ x : Record n m j, if tag k x = b then ∏ i, π.prob (x i) else 0
  have lo (j b) : 0 ≤ g j b := sum_nonneg fun _ _ =>
    ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl
  have hi (j b) : g j b ≤ 1 := by
    refine le_trans ?_ (iid_total j _ π.mass).le
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_rfl
    · exact prod_nonneg fun _ _ => π.nonneg _
  let p (b) := ∑' j, pois a j * g j b
  have calcAvg (f : Tag n m k → ℝ) :
      HasSum (fun j => pois a j * avg π j (fun x => f (tag k x))) (∑ b, p b * f b) := by
    refine (hasSum_sum (s := univ) fun b _ =>
      ((summable_pois_mul (f := fun j => g j b) ha
        (fun j => lo j b) (fun j => hi j b)).hasSum.mul_right (f b))).congr_fun fun j => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    simp only [g,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [avg]
  refine ⟨p,fun b => tsum_nonneg fun j => mul_nonneg (pois_nonneg ha j) (lo j b),?_,calcAvg⟩
  have h := calcAvg (fun _ => 1)
  simp only [avg,mul_one,iid_total _ π.prob π.mass] at h
  exact h.unique (hasSum_pois ha)


/-- Losing all success on the short records costs at most exp(-9k). -/
theorem short_tail {f : ℕ → ℝ} {v : ℝ} (k : ℕ) (hs : s ≤ 1)
    (nn : ∀ j, 0 ≤ f j) (long : ∀ j, k ≤ j → s ≤ f j)
    (h : HasSum (fun j => pois (16*k) j * f j) v) :
    s - Real.exp (-9*(k:ℝ)) ≤ v := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have small : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg,one_div]
    rw [inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 3]
  let a := 16*(k:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have tail : Real.exp (a * Real.exp (-3) - a) * Real.exp (3*k) ≤ Real.exp (-9*k) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold a
    linarith only [mul_le_mul_of_nonneg_left small hk]
  have bound : 1*s ≤ v + Real.exp (a * Real.exp (-3) - a) * Real.exp (3*k) := by
    refine hasSum_le ?_ ((hasSum_pois ha).mul_right s)
      (h.add ((hasSum_pois_pow a (Real.exp (-3))).mul_right (Real.exp (3*k))))
    intro j
    change pois a j * s ≤ pois a j * f j + pois a j * Real.exp (-3)^j * Real.exp (3*k)
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pois_nonneg ha j)
    by_cases hkj : k ≤ j
    · exact (long j hkj).trans (le_add_of_nonneg_right (by positivity))
    have hj : (j:ℝ) ≤ k := Nat.cast_le.mpr (le_of_not_ge hkj)
    refine hs.trans (le_add_of_nonneg_of_le (nn j) ?_)
    rw [← Real.exp_nat_mul,← Real.exp_add, Real.one_le_exp_iff]
    linarith
  linarith only [tail,bound]

end BorIID


open BorIID
open private bor_inclusion from MatrixCompletion.BorList in
/-- Transfer a common guaranteed success on ordered records to independent
inclusion, using the same simulation for all targets with a given profile. -/
theorem bor_iid_transfer (hk : 0 < k) (ht : t ≤ s - Real.exp (-9*(k:ℝ)))
    (iidok : ∀ z : Scores n m, Realized r z →
      ∃ π : Law n m, ∃ A : (Fin k → Entry n m) → BorRule n m,
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          s ≤ ∑ x, (∏ j, π.prob (x j)) * (A x).success (univ.image x) X) :
    BorFeasible n m r (1-t) (16*(k:ℝ)) := by
  intro z hz
  obtain ⟨π,A,ok⟩ := iidok z hz
  have ha : 0 < 16*(k:ℝ) := by positivity
  obtain ⟨law,ind,cost⟩ := bor_inclusion π.prob π.nonneg π.mass _ ha.le
  obtain ⟨p,nn,mass,avgTag⟩ := mix π k ha.le
  refine ⟨_,law,ind,cost,Tag n m k,inferInstance,Prod.snd,p,nn,mass,?_,rule A,?_⟩
  · intro E
    have a := avgTag (fun b => if E b.2 then 1 else 0)
    simp only [avg,tag,mul_ite,mul_one,mul_zero] at a
    exact (poissonized_iid _ π E).unique a
  intro X S hS
  have okX := ok X S hS
  have hs : s ≤ 1 := by
    refine okX.trans (le_trans ?_ (iid_total k π.prob π.mass).le)
    exact sum_le_sum fun x _ => mul_le_of_le_one_right
      (prod_nonneg fun _ _ => π.nonneg _) ((A x).le_one _ _)
  rw [sub_sub_cancel]
  refine ht.trans (short_tail k hs ?_ ?_ (avgTag (reward A X)))
  · intro j
    exact sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => π.nonneg _)
      ((rule A _).nonneg _ _)
  · intro j hj
    rw [avg_long π A X hj]
    exact okX


open Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

/-- Omitting the measurability requirement preserves every iid guarantee. -/
theorem bor_iid_budget (hn : 0 < n) (hm : 0 < m)
    (iidok : ∀ z : Scores n m, Realized r z →
      ∃ π : Law n m, ∃ A : (Fin k → Entry n m) → BorRule n m,
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          s ≤ ∑ x, (∏ j, π.prob (x j)) * (A x).success (univ.image x) X) :
    (k:ℝ) ∈ iidBudgets n m r (1-s) := by
  have all (z : Scores n m) :
      ∃ π : Law n m, ∃ A : (Fin k → Entry n m) → BorRule n m,
        ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
          s ≤ ∑ x, (∏ j, π.prob (x j)) * (A x).success (univ.image x) X := by
    by_cases hz : Realized r z
    · exact iidok z hz
    · exact ⟨productPlan hn hm r z,fun _ => copyRule n m,
        fun X S e => (hz ⟨X,S,e⟩).elim⟩
  choose π A ok using all
  refine ⟨k,rfl,π,fun z x Y => ⟨(A z x).kernel Y,inferInstance⟩,?_⟩
  intro X S
  unfold Leverage.error rectRecordRisk
  simp only [mul_sub,mul_one,sum_sub_distrib,iid_total _ _ (π (scores S)).mass]
  exact sub_le_sub_left (ok _ X S rfl) 1

end
end MatrixCompletion.Nonadaptive

