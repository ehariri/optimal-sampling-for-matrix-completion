import MatrixCompletion.FrExponentGraph

/-! # The weighted obstruction for the two-sided rotation family -/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m k f : ℕ} {Δ B C H : ℝ} {w : Weight n m} {δ : ℝ}

/-- The translate-averaging input. The support of the second weight can
extend beyond the original grid. -/
def Weights (Δ C : ℝ) : Prop :=
  ∀ {f : ℕ} {B H : ℝ} (R : FrRotations f Δ B) (V : Type) [Fintype V], C ≤ H →
    ∃ (w p : (V → R.Λ) → ℝ) (G A : Finset (V → R.Λ)),
    (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ p x) ∧
    (∀ x, x ∉ A → p x = 0) ∧ (0 < ∑ x ∈ G, w x) ∧
    ((∑ x ∈ A, p x) ≤ Real.exp (C*f*Fintype.card V/H^2) * ∑ x ∈ G, w x) ∧
    (∀ x ∈ G, ∀ j i, |(x j).val i| ≤ 2*H) ∧
    (∀ x ∈ G, ∀ y : V → R.Λ, (∀ j i, |(y j).val i| ≤ Δ) → 2*w x ≤ p (x+y) + p (x-y))

variable (R : FrRotations f Δ B) (hn : 2 ≤ n) (hm : 2 ≤ m)

private theorem side_count {l : ℕ} (e : Fin l → V n m)
    (G : Finset (Config R n m)) (hp : 1 ≤ H)
    (small : ∀ x ∈ G, ∀ j i, |(x j).val i| ≤ 2*H) :
    ((G.image (fun x => gram (label R x ∘ e))).card : ℝ) ≤
      Real.exp (B*f*(H+Real.log ((l:ℝ)+1))) := by
  have h := R.count l hp (G.image fun x => x ∘ e) (by
    intro x hx j i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact small _ hy _ _)
  rw [image_image] at h
  exact h

private theorem code_count (G : Finset (Config R n m)) (hp : 1 ≤ H)
    (small : ∀ x ∈ G, ∀ j i, |(x j).val i| ≤ 2*H) :
    ((G.image (key R)).card : ℝ) ≤
      Real.exp (B*f*(H+Real.log ((↑(n-2):ℝ)+1))) *
      Real.exp (B*f*(H+Real.log ((↑(m-2):ℝ)+1))) := by
  refine le_trans ?_ (mul_le_mul (side_count R Sum.inl G hp small)
    (side_count R Sum.inr G hp small) (Nat.cast_nonneg _) (Real.exp_pos _).le)
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩

private theorem translate (G A : Finset (Config R n m)) (p v : Config R n m → ℝ)
    (nn : ∀ x, 0 ≤ v x) (sup : ∀ x, x ∉ A → v x = 0)
    (Ω : Sample n m) (c : ℝ)
    (cap : ∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, reading R hn hm Ω x = reading R hn hm Ω y) →
      ∑ x ∈ S, p x ≤ c)
    (T : Finset (Config R n m)) (g : Config R n m → Config R n m) (inj : Function.Injective g)
    (edge : ∀ t ∈ T, closedShift R hn hm Ω (g t)) :
    (∑ x ∈ G, ∑ t ∈ T, p x * v (x + g t)) ≤
      (G.image (key R)).card * c * ∑ x ∈ A, v x :=
  charge (G:=G) (A:=A) (T:=T) (p:=p) (u:=v) (enc:=key R) (obs:=reading R hn hm Ω)
    (fun x t => x + g t) nn sup cap
    (fun _ _ _ _ _ _ h => inj (add_left_cancel h))
    (fun _ _ _ _ _ ht _ hi => shift_collision R hn hm (edge _ ht) (edge _ hi))

private theorem translated_mask (hd : 1 ≤ Δ) (G A : Finset (Config R n m))
    (p u v : Config R n m → ℝ) (up : ∀ x, 0 ≤ u x) (pp : ∀ x, 0 ≤ p x)
    (nn : ∀ x, 0 ≤ v x) (sup : ∀ x, x ∉ A → v x = 0)
    (smooth : ∀ x ∈ G, ∀ y : Config R n m, (∀ j i, |(y j).val i| ≤ Δ) →
      2*u x ≤ v (x+y) + v (x-y))
    (Ω : Sample n m) (c : ℝ)
    (cap : ∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, reading R hn hm Ω x = reading R hn hm Ω y) →
      ∑ x ∈ S, p x ≤ c) :
    (∑ x ∈ G, p x * u x) ≤ c * ((G.image (key R)).card * (∑ x ∈ A, v x) /
      (2:ℝ)^(f*(Fintype.card (V n m)-Ω.card))) := by
  obtain ⟨T,size,small,same⟩ := shifts R hn hm hd Ω
  have a := translate R hn hm G A p v nn sup Ω c cap T id Function.injective_id same
  have b := translate R hn hm G A p v nn sup Ω c cap T Neg.neg neg_injective
    (fun _ ht => neg_closed R hn hm (same _ ht))
  have h : 2 * T.card * (∑ x ∈ G, p x * u x) ≤
      2 * ((G.image (key R)).card * c * ∑ x ∈ A, v x) := by
    rw [two_mul ((G.image _).card * c * _)]
    refine le_trans ?_ (add_le_add a b)
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib]
    calc
      _ = ∑ _t ∈ T, p x * (2*u x) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun t ht => by
        simpa only [mul_add,sub_eq_add_neg,id] using
          mul_le_mul_of_nonneg_left (smooth x hx t (small _ ht)) (pp x)
  have sz : (2:ℝ)^(f*(Fintype.card (V n m)-Ω.card)) ≤ T.card := by exact_mod_cast size
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ne : 0 ≤ ∑ x ∈ G, p x * u x := sum_nonneg fun _ _ => mul_nonneg (pp _) (up _)
  linarith only [h,mul_le_mul_of_nonneg_right sz ne]

/-- The exponent loss separates the two Gram counts, the cost of
translation, and the free components of the mask. -/
def gap (n m k : ℕ) (B C H : ℝ) :=
  B*(H+Real.log ((↑(n-2):ℝ)+1)) + B*(H+Real.log ((↑(m-2):ℝ)+1)) +
    C*Fintype.card (V n m)/H^2 - (↑(Fintype.card (V n m)-k):ℝ)*Real.log 2

include R hn hm in
theorem weighted_bound (hd : 1 ≤ Δ) (hc : 1 ≤ C) (hH : C ≤ H) (smooth : Weights Δ C)
    (hw : IsLaw w) (hu : δ < 1) (ok : ∀ z, Solves 2 δ z w) (fixed : Fixed w k) :
    1-δ ≤ Real.exp (f * gap n m k B C H) := by
  obtain ⟨u,v,G,A,up,vp,sup,mass,frac,small,good⟩ := smooth R (V n m) hH
  let D := (2:ℝ)^(f*(Fintype.card (V n m)-k))
  let L := (G.image (key R)).card * (∑ x ∈ A, v x) / D
  have dp : 0 < D := by unfold D; positivity
  refine test R hn hm hw hu ok fixed G up (L:=L) ?_ mass ?_
  · intro Ω size p pp cap
    simpa only [size,L,D] using translated_mask R hn hm hd G A p u v up pp vp sup good Ω (w Ω) cap
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul
    (code_count R G (hc.trans hH) small) frac
    (sum_nonneg fun _ _ => vp _) (by positivity)) dp.le) ?_
  apply le_of_eq
  rw [div_eq_iff dp.ne']
  unfold D gap
  rw [← Real.exp_log (show (0:ℝ)<2 by norm_num),← Real.exp_nat_mul]
  simp only [Real.log_exp,Nat.cast_mul]
  simp only [← mul_assoc]
  rw [← Real.exp_add,← Real.exp_add,mul_right_comm _ (∑ x ∈ G, u x),← Real.exp_add]
  congr 2
  ring

end
end MatrixCompletion.Nonadaptive.Frontier
