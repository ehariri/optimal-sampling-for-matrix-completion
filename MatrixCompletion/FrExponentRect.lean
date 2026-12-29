import MatrixCompletion.FrExponentGraph

/-! # Rectangular improvement by changing only unseen left vertices -/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m k b f : ℕ} {Δ B : ℝ} {w : Weight n m} {δ : ℝ}

private theorem unseen (hn : 2 ≤ n) (Ω : Sample n m) (room : Ω.card + b ≤ n-2) :
    ∃ e : Fin b ↪ Fin (n-2), ∀ a ∈ Ω, ∀ i, left hn m a.1 ≠ some (.inl (e i)) := by
  let S := Ω.image (fun a => left hn m a.1)
  let D := univ.filter (fun j : Fin (n-2) => some (.inl j) ∈ S)
  have used : D.card ≤ Ω.card := by
    refine le_trans ?_ (card_image_le (s:=Ω) (f:=fun a => left hn m a.1))
    refine card_le_card_of_injOn (fun i => some (.inl i)) ?_ ?_
    · exact fun i hi => (mem_filter.mp hi).2
    exact fun i _ j _ h => Sum.inl.inj (Option.some.inj h)
  have size : Fintype.card (Fin b) ≤ Fintype.card ↥(Dᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let g : Fin b ↪ Fin (n-2) := e.trans (Function.Embedding.subtype _)
  refine ⟨g,fun a ha i eq => ?_⟩
  have hit : some (.inl (g i)) ∈ S := mem_image.mpr ⟨_,ha,eq⟩
  exact (mem_compl.mp (e i).property) (mem_filter.mpr ⟨mem_univ _,hit⟩)

variable (R : FrRotations f Δ B) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (e : Fin b ↪ Fin (n-2))

private def part (x : Config R n m) : ℂ := ∑ i, R.a (x (.inl (e i))) ^ 2

private theorem same_read {Ω : Sample n m}
    (miss : ∀ a ∈ Ω, ∀ i, left hn m a.1 ≠ some (.inl (e i)))
    {x y : Config R n m} (outside : ∀ j, (¬∃ i, Sum.inl (e i) = j) → x j = y j)
    (h : part R e x = part R e y) : reading R hn hm Ω x = reading R hn hm Ω y := by

  have rhs (j : Fin (m-2)) : x (.inr j) = y (.inr j) := outside _ (by simp)
  have keyeq : key R x = key R y := by
    apply Prod.ext
    · let s := univ.image e
      have rest : ∀ j ∈ sᶜ, x (.inl j) = y (.inl j) := by
        intro j hj
        apply outside
        rintro ⟨i,eq⟩
        exact mem_compl.mp hj (mem_image.mpr ⟨_,mem_univ i,Sum.inl.inj eq⟩)
      change (∑ j, R.a (x (.inl j))^2) = ∑ j, R.a (y (.inl j))^2
      rw [← sum_add_sum_compl s (fun j => R.a (x (.inl j))^2),
          ← sum_add_sum_compl s (fun j => R.a (y (.inl j))^2)]
      exact congrArg₂ (· + ·) (by unfold s; rw [sum_image e.injective.injOn,
        sum_image e.injective.injOn]; exact h) (sum_congr rfl fun j hj => by rw [rest _ hj])
    change gram (label R x ∘ Sum.inr) = gram (label R y ∘ Sum.inr)
    exact congrArg gram (funext fun j => congrArg R.a (rhs j))
  have pin : closedShift R hn hm Ω 0 := by
    intro a _
    cases left hn m a.1 <;> cases right n hm a.2 <;> rfl
  refine shift_collision R hn hm (z:=y-x) ?_ pin keyeq (by abel)
  intro a ha
  have l : (left hn m a.1).elim 0 (y-x) = 0 := by
    have h0 := miss a ha
    unfold left at *
    cases val : (layout hn).symm a.1 with
    | inr i => rfl
    | inl i =>
      change y (.inl i) - x (.inl i) = 0
      exact sub_eq_zero.mpr (outside _ (by
        rintro ⟨j,eq⟩
        apply h0 j
        simp [val,node,Sum.inl.inj eq])).symm
  rw [l,right]
  cases (layout hm).symm a.2 with
  | inr i => rfl
  | inl i => exact (sub_eq_zero.mpr (rhs i).symm).symm

private theorem rect_mask (hd : 1 ≤ Δ) (Ω : Sample n m) (room : Ω.card+b ≤ n-2)
    (G : Finset (Config R n m)) (U : Finset R.Λ) (size : 2^f ≤ U.card)
    (tiny : ∀ x ∈ U, ∀ i, |x.val i| ≤ Δ) (grid : ∀ x, x ∈ G ↔ ∀ j, x j ∈ U)
    (p : Config R n m → ℝ) (pp : ∀ x, 0 ≤ p x) (c : ℝ) (cp : 0 ≤ c)
    (cap : ∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, reading R hn hm Ω x = reading R hn hm Ω y) →
          ∑ x ∈ S, p x ≤ c) :
    (∑ x ∈ G, p x * 1) ≤ c *
        (Real.exp (B*f*(Δ+Real.log ((b:ℝ)+1))) * G.card / 2^(f*b)) := by
  obtain ⟨e,miss⟩ := unseen hn Ω room
  let J : Fin b → V n m := fun i => .inl (e i)
  have ji : Function.Injective J := fun _ _ h => e.injective (Sum.inl.inj h)
  let T := (univ : Finset (Fin b → ↥U))
  let D (x : Config R n m) (z : Fin b → ↥U) := Function.extend J (fun i => (z i).val) x
  let u (x : Config R n m) := if x ∈ G then (1:ℝ) else 0
  have one (x) (hx : x ∈ G) (z : Fin b → ↥U) : u (D x z) = 1 := by
    apply if_pos
    apply (grid _).mpr
    intro j
    by_cases h : ∃ i, J i = j
    · obtain ⟨i,rfl⟩ := h
      unfold D; rw [ji.extend_apply]
      exact (z _).property
    unfold D; rw [Function.extend_apply' _ _ j h]
    exact (grid _).mp hx _

  have inj (x : Config R n m) (_ : x ∈ G) (z : Fin b → ↥U) (_ : z ∈ T)
      (t : Fin b → ↥U) (_ : t ∈ T) (eq : D x z = D x t) : z = t := by
    funext i
    apply Subtype.ext
    have h := congrFun eq (J i)
    unfold D at h; rwa [ji.extend_apply,ji.extend_apply] at h
  have collision (x) (_ : x ∈ G) (y) (_ : y ∈ G) (z) (_ : z ∈ T) (t) (_ : t ∈ T)
      (he : part R e x = part R e y) (eq : D x z = D y t) :
      reading R hn hm Ω x = reading R hn hm Ω y := by
    refine same_read R hn hm e miss ?_ he
    intro i hi
    have h := congrFun eq i
    unfold D at h; rwa [Function.extend_apply' _ _ i hi,Function.extend_apply' _ _ i hi] at h
  have h := charge (u:=u) (A:=G) (enc:=part R e) D
    (fun x => by unfold u; split <;> norm_num) (fun x hx => if_neg hx) cap inj collision
  have card : ((G.image (part R e)).card : ℝ) ≤
      Real.exp (B*f*(Δ+Real.log ((b:ℝ)+1))) := by
    have val := R.count b hd (G.image fun x => x ∘ J) (by
      intro x hx j i
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have a := tiny _ ((grid _).mp hy (J j)) i
      exact a.trans (by linarith))
    rw [image_image] at val
    exact val

  have ts : (2:ℝ)^(f*b) ≤ T.card := by
    unfold T
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left size b
  have tot : (∑ x ∈ G, u x) = G.card := by
    calc
      _ = ∑ _ ∈ G, (1:ℝ) := sum_congr rfl fun x hx => if_pos hx
      _ = _ := by simp
  rw [tot] at h
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ x ∈ G, p x * 1) * T.card := mul_le_mul_of_nonneg_left ts
      (sum_nonneg fun _ _ => mul_nonneg (pp _) zero_le_one)
    _ = ∑ x ∈ G, ∑ z ∈ T, p x * u (D x z) := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      simp only [one _ hx,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := h.trans (by
      rw [← mul_assoc c,mul_comm c]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right card cp) (Nat.cast_nonneg _))

/-- Each missed free row permits an independent replacement. Reconstructing
the Gram of the altered rows accounts for the entire code cost. -/
def rectGap (b : ℕ) (Δ B : ℝ) :=
  B*(Δ+Real.log ((b:ℝ)+1)) - b*Real.log 2

include R hn hm in
theorem rectangular_bound (hd : 1 ≤ Δ) (room : k + b ≤ n-2)
    (hw : IsLaw w) (hu : δ < 1) (ok : ∀ z, Solves 2 δ z w) (fixed : Fixed w k) :
    1-δ ≤ Real.exp (f * rectGap b Δ B) := by
  obtain ⟨U,size,tiny⟩ := R.short
  let G := univ.image (fun y : V n m → ↥U => fun j => (y j).val)
  have grid (x : Config R n m) : x ∈ G ↔ ∀ j, x j ∈ U := by
    constructor
    · intro hx j
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact (y j).property
    intro h
    exact mem_image.mpr ⟨fun j => ⟨x j,h j⟩,mem_univ _,rfl⟩
  have g : G.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) size)
    exact ⟨fun _ => x,(grid _).mpr (fun _ => hx)⟩
  let L := Real.exp (B*f*(Δ+Real.log ((b:ℝ)+1))) * G.card / 2^(f*b)
  refine test R hn hm hw hu ok fixed G (u:=fun _ => 1) (fun _ => zero_le_one)
    (L:=L) ?_ ?_ ?_
  · intro Ω sz p pp cap
    exact rect_mask R hn hm hd Ω (b:=b) (by omega) G U size tiny grid p pp _ (hw.1 _) cap
  · simpa using card_pos.mpr g
  simp only [L,rectGap,sum_const,nsmul_eq_mul,mul_one]
  apply le_of_eq
  rw [div_eq_iff (by positivity),← Real.exp_log (show (0:ℝ)<2 by norm_num),← Real.exp_nat_mul]
  simp only [Real.log_exp,Nat.cast_mul]
  rw [mul_right_comm _ (G.card:ℝ),← Real.exp_add]
  congr 2
  ring

end
end MatrixCompletion.Nonadaptive.Frontier
