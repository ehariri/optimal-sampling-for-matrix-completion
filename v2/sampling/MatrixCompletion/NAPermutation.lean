import MatrixCompletion.Foundations

/-! # Revealing disjoint blocks under one uniform permutation

We count permutations by transposing a fresh index with each index outside
the already exposed set. This preserves every event determined by earlier
exposures, even if the forbidden sets for different blocks overlap.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

variable {s w : ℕ} {d : ℝ}

private abbrev Perm (s : ℕ) := Equiv.Perm (Fin s)

private def mass (E : Perm s → Prop) : ℝ :=
  ∑ σ, if E σ then (1:ℝ) else 0

private theorem mass_nonneg (E : Perm s → Prop) : 0 ≤ mass E := by
  unfold mass
  positivity

private def Known (T : Finset (Fin s)) (E : Perm s → Prop) : Prop :=
  ∀ σ τ, (∀ x ∈ T, σ x = τ x) → (E σ ↔ E τ)

private theorem map_eq_of_agree {T : Finset (Fin s)} {σ τ : Perm s}
    (eq : ∀ x ∈ T, σ x = τ x) : T.map σ.toEmbedding = T.map τ.toEmbedding := by
  rw [map_eq_image, map_eq_image]
  exact image_congr eq

/-- Each image has at most d forbidden locations among the remaining indices. -/
private theorem safe_count (hs : 0 < s) (hd : 0 ≤ d)
    (A S : Finset (Fin s)) (room : s ≤ 2*A.card) (small : (S.card : ℝ) ≤ d)
    (σ : Perm s) :
    max 0 (1-2*d/s) * A.card ≤ ∑ y ∈ A, if σ y ∉ S then (1:ℝ) else 0 := by
  have sub : ((A.filter fun y => σ y ∈ S).map σ.toEmbedding) ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  have bad := card_le_card sub
  rw [card_map] at bad
  have parts := filter_card_add_filter_neg_card_eq_card (s:=A) (fun y => σ y ∈ S)
  have bound : (A.card : ℝ) ≤ S.card + ((A.filter fun y => σ y ∉ S).card : ℝ) := by
    exact_mod_cast (show A.card ≤ S.card + (A.filter fun y => σ y ∉ S).card by omega)
  have cost : d ≤ (2*d/s) * A.card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ 2*A.card by exact_mod_cast room) hd]
  rw [sum_boole, max_mul_of_nonneg _ _ (Nat.cast_nonneg _), zero_mul]
  exact max_le (Nat.cast_nonneg _) (by linarith only [bound,small,cost])

/-- Conditional lower bound for one more fresh index. -/
private theorem expose (hs : 0 < s) (hd : 0 ≤ d)
    (T S : Finset (Fin s)) (E : Perm s → Prop) (known : Known T E)
    (x : Fin s) (fresh : x ∉ T) (room : 2*T.card ≤ s) (small : (S.card:ℝ) ≤ d) :
    max 0 (1-2*d/s) * mass E ≤ mass (fun σ => E σ ∧ σ x ∉ S) := by
  let A := (univ : Finset (Fin s)) \ T
  have enough : s ≤ 2*A.card := by
    unfold A
    rw [card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin]
    omega
  have pos : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  let F (σ : Perm s) := if E σ ∧ σ x ∉ S then (1:ℝ) else 0
  have count (σ : Perm s) :
      max 0 (1-2*d/s) * A.card * (if E σ then (1:ℝ) else 0) ≤
      ∑ y ∈ A, F (σ * Equiv.swap x y) := by
    have eq (y : Fin s) (hy : y ∈ A) :
        F (σ * Equiv.swap x y) = if E σ ∧ σ y ∉ S then (1:ℝ) else 0 := by
      have h : E (σ * Equiv.swap x y) ↔ E σ := by
        apply known
        intro z hz
        have zx : z ≠ x := by rintro rfl; exact fresh hz
        have zy : z ≠ y := by rintro rfl; exact (mem_sdiff.mp hy).2 hz
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne zx zy]
      simp only [F,h,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    rw [sum_congr rfl eq]
    by_cases he : E σ
    · simpa [he] using safe_count hs hd A S enough small σ
    · simp [he]
  have total := sum_le_sum (s := univ) fun σ _ => count σ
  have perm (y : Fin s) : ∑ σ, F (σ * Equiv.swap x y) = mass (fun σ => E σ ∧ σ x ∉ S) := by
    refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap x y)) F).trans ?_
    unfold mass
    refine sum_congr rfl fun σ _ => ?_
    dsimp [F]
    split_ifs <;> rfl
  rw [← mul_sum, sum_comm] at total
  simp_rw [perm] at total
  rw [sum_const,nsmul_eq_mul] at total
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold mass at *
  linarith only [total]

private theorem expose_block (hs : 0 < s) (hd : 0 ≤ d)
    (T B S : Finset (Fin s)) (E : Perm s → Prop) (known : Known T E)
    (fresh : Disjoint T B) (room : 2*(T.card+B.card) ≤ s+2) (small : (S.card:ℝ) ≤ d) :
    max 0 (1-2*d/s) ^ B.card * mass E ≤
      mass (fun σ => E σ ∧ Disjoint (B.map σ.toEmbedding) S) := by
  induction B using Finset.induction_on with
  | empty => simp [mass]
  | @insert x B hx ih =>
    rw [card_insert_of_notMem hx] at room ⊢
    obtain ⟨xt,ds⟩ := disjoint_insert_right.mp fresh
    let F (σ : Perm s) := E σ ∧ Disjoint (B.map σ.toEmbedding) S
    have kf : Known (T ∪ B) F := by
      intro σ τ eq
      have em := known σ τ (fun i hi => eq i (mem_union_left _ hi))
      have eb := map_eq_of_agree (T := B) (σ := σ) (τ := τ)
        (fun i hi => eq i (mem_union_right _ hi))
      simp only [F, em, eb]
    have fresh' : x ∉ T ∪ B := by simp [xt,hx]
    have minRoom : 2 * (T ∪ B).card ≤ s := by
      have h := card_union_le T B
      omega
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih ds (by omega)) (le_max_left _ _)).trans ?_
    have bound := expose hs hd (T ∪ B) S F kf x fresh' minRoom small
    simpa only [F,map_insert,disjoint_insert_left,Equiv.toEmbedding_apply,
      and_assoc,and_left_comm,and_comm] using bound

private theorem bounded_avoid (hs : 0 < s) (hd : 0 ≤ d)
    (T B S : Finset (Fin s)) (E : Perm s → Prop) (known : Known T E)
    (fresh : Disjoint T B) (room : 2*(T.card+B.card) ≤ s+2) (small : (S.card:ℝ) ≤ d)
    (width : B.card ≤ w) :
    max 0 (1-2*d/s) ^ w * mass E ≤
      mass (fun σ => E σ ∧ Disjoint (B.map σ.toEmbedding) S) := by
  have cap : max 0 (1-2*d/s) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (by positivity))
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (le_max_left _ _) cap width) (mass_nonneg E)).trans
    (expose_block hs hd T B S E known fresh room small)

/-- A uniformly permuted block of width at most w avoids a fixed forbidden set. -/
theorem perm_avoid (hs : 0 < s) (B S : Finset (Fin s))
    (width : B.card ≤ w) (room : 2*w ≤ s+2) :
    max 0 (1 - 2*(S.card:ℝ)/s)^w ≤
      (∑ σ : Equiv.Perm (Fin s), if Disjoint (B.map σ.toEmbedding) S then (1:ℝ) else 0) /
        Fintype.card (Equiv.Perm (Fin s)) := by
  have cnt : 0 < (Fintype.card (Equiv.Perm (Fin s)):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ cnt).mpr
  have hb := bounded_avoid hs (Nat.cast_nonneg S.card) ∅ B S (fun _ => True)
    (fun _ _ _ => Iff.rfl) (by simp) (by simp; omega) le_rfl width
  simpa [mass,Perm] using hb

/-- If enough columns remain, an entire block can avoid its forbidden set. -/
theorem perm_avoid_exists (B S : Finset (Fin s)) (h : B.card + S.card ≤ s) :
    ∃ σ : Equiv.Perm (Fin s), Disjoint (B.map σ.toEmbedding) S := by
  have room : B.card ≤ ((univ : Finset (Fin s)) \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
    omega
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq room
  let e := Finset.equivOfCardEq card.symm
  refine ⟨e.extendSubtype,disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact (mem_sdiff.mp (sub (e.extendSubtype_mem y hy))).2

private def allHit {ι : Type} (J : Finset ι) (B S : ι → Finset (Fin s))
    (σ : Perm s) : Prop :=
  ∀ i ∈ J, ¬ Disjoint ((B i).map σ.toEmbedding) (S i)

private theorem allHit_mass {ι : Type} (hs : 0 < s) (hd : 0 ≤ d)
    (J : Finset ι) (B S : ι → Finset (Fin s))
    (disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (width : ∀ i ∈ J, (B i).card ≤ w)
    (small : ∀ i ∈ J, ((S i).card:ℝ) ≤ d)
    (room : 2 * (J.card * w) ≤ s + 2) :
    mass (allHit J B S) ≤
      (1 - (max 0 (1 - 2*d/s))^w)^J.card * Fintype.card (Perm s) := by
  induction J using Finset.induction_on with
  | empty => simp [mass,allHit]
  | @insert i J hi ih =>
    let T := J.biUnion B
    let E := allHit J B S
    have known : Known T E := by
      intro σ τ eq
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have moved := map_eq_of_agree (σ := σ) (τ := τ) (T := B j)
        (fun u hu => eq u (mem_biUnion.mpr ⟨j,hj,hu⟩))
      rw [moved]
    have old {j} (hj : j ∈ J) : j ∈ insert i J := mem_insert_of_mem hj
    have fresh : Disjoint T (B i) := by
      rw [show T = J.biUnion B from rfl, disjoint_biUnion_left]
      intro j hj
      exact disj j (old hj) i (mem_insert_self _ _) (by rintro rfl; contradiction)
    have cap : T.card ≤ J.card * w := by
      calc
        _ ≤ ∑ j ∈ J, (B j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ J, w := sum_le_sum (fun j hj => width j (old hj))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have wi := width i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi,add_mul,one_mul] at room
    have prior := ih (fun j hj k hk => disj j (old hj) k (old hk))
      (fun j hj => width j (old hj)) (fun j hj => small j (old hj)) (by omega)
    have avoid := bounded_avoid hs hd T (B i) (S i) E known fresh
      (by omega) (small i (mem_insert_self _ _)) wi
    have split : mass (allHit (insert i J) B S) +
        mass (fun σ => E σ ∧ Disjoint ((B i).map σ.toEmbedding) (S i)) = mass E := by
      unfold mass
      rw [← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      have eq : allHit (insert i J) B S σ ↔
          ¬ Disjoint ((B i).map σ.toEmbedding) (S i) ∧ E σ := by
        simp only [allHit,E,forall_mem_insert]
      rw [if_congr eq rfl rfl]
      by_cases h : E σ <;> by_cases h' : Disjoint ((B i).map σ.toEmbedding) (S i) <;>
        simp [h,h']
    have pos : 0 ≤ 1 - (max 0 (1-2*d/s))^w :=
      sub_nonneg.mpr (pow_le_one₀ (le_max_left _ _)
        (max_le zero_le_one (sub_le_self _ (by positivity))))
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left prior pos)
    change _ ≤ (1 - (max 0 (1 - 2*d/s))^w) * mass E
    linarith only [split,avoid]

/-- Under a uniform permutation, the probability of hitting all the
specified sets is bounded above even when those sets overlap.
Only the blocks being permuted have to be pairwise disjoint. -/
theorem perm_all_hit {ι : Type} (hs : 0 < s) (hd : 0 ≤ d)
    (J : Finset ι) (B S : ι → Finset (Fin s))
    (disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (width : ∀ i ∈ J, (B i).card ≤ w)
    (small : ∀ i ∈ J, ((S i).card:ℝ) ≤ d)
    (room : 2 * (J.card * w) ≤ s + 2) :
    (∑ σ : Equiv.Perm (Fin s), if ∀ i ∈ J, ¬ Disjoint ((B i).map σ.toEmbedding) (S i)
      then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (Fin s)) ≤
      (1 - (max 0 (1 - 2*d/s))^w)^J.card := by
  have cnt : 0 < (Fintype.card (Equiv.Perm (Fin s)):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ cnt).mpr
  refine le_trans ?_ (allHit_mass hs hd J B S disj width small room)
  unfold mass allHit
  refine sum_le_sum fun σ _ => ?_
  split_ifs <;> exact le_rfl

end
end MatrixCompletion.Nonadaptive
