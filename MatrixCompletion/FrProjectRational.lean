import MatrixCompletion.FrProjectPrime
import MatrixCompletion.FrProjectFour

/-! # Second columns with a common small alphabet for all six ratios -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset

def shift (z : ℝ) : ℝ := (2*z+1)/(z+1)

private theorem shift_inj {n : ℕ} : Set.InjOn shift (alphabet n : Set ℝ) := by
  have pos (x : ℝ) (h : x ∈ alphabet n) : 0 < x := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have h₁ : 0 < a := (mem_Icc.mp ha).1
    have h₂ : 0 < b := (mem_Icc.mp hb).1
    change 0 < (a:ℝ)/b
    positivity
  intro x hx y hy h
  have := pos x hx
  have := pos y hy
  unfold shift at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  linarith

private theorem bounded_col (p : Nat.Primes) {u : ℕ} (hu : u ∈ Ico 1 (p:ℕ))
    {n : ℕ} {z : ℝ} (hz : z ∈ alphabet (n/(10*(p:ℕ)))) :
    (∀ i, col (slope p u) (shift z) i ≠ 0) ∧
      ∀ i j, ratio i j (slope p u) (shift z) ∈ alphabet n := by
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp he
  let v : ℕ := p
  have hv : 0 < v := p.property.pos
  have ap : 0 < a := (mem_Icc.mp ha).1
  have bp : 0 < b := (mem_Icc.mp hb).1
  have ua : u < v := (mem_Ico.mp hu).2
  have an : a*(10*v) ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mp (mem_Icc.mp ha).2
  have bn : b*(10*v) ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mp (mem_Icc.mp hb).2
  have cu : u*a < v*a := Nat.mul_lt_mul_of_pos_right ua ap
  have du : u*b < v*b := Nat.mul_lt_mul_of_pos_right ua bp
  have sub₁ : u*(2*a+b) < 2*v*(a+b) := by nlinarith
  have sub₂ : u*(a+b) < 2*v*(2*a+b) := by nlinarith
  let W : ℝ := 2 * (v:ℝ) * (a+b)
  have wp : 0 < W := by unfold W; positivity
  change (∀ i, col (u/(2*(v:ℝ))) (shift ((a:ℝ)/b)) i ≠ 0) ∧
    ∀ i j, ratio i j (u/(2*(v:ℝ))) (shift ((a:ℝ)/b)) ∈ alphabet n
  have sy : shift ((a:ℝ)/b) = (2*(a:ℝ)+b)/(a+b) := by
    unfold shift; field_simp
  rw [sy]
  let t : ℝ := u/(2*(v:ℝ))
  let y := (2*(a:ℝ)+b)/(a+b)
  have entry (i : Fin 4) : ∃ c ∈ Icc 1 n, col t y i * W = (c:ℝ) := by
    fin_cases i
    · refine ⟨2*v*(2*a+b)+u*(a+b),mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
      simp [t,y,W]; field_simp
    · refine ⟨2*v*(a+b)-u*(2*a+b),mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans (by nlinarith)⟩,?_⟩
      rw [Nat.cast_sub sub₁.le]
      simp [t,y,W]; field_simp
    · refine ⟨2*v*(2*a+b)-u*(a+b),mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans (by nlinarith)⟩,?_⟩
      rw [Nat.cast_sub sub₂.le]
      simp [t,y,W]; field_simp
    · refine ⟨2*v*(a+b)+u*(2*a+b),mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
      simp [t,y,W]; field_simp
  constructor
  · intro i
    obtain ⟨c,hc,h⟩ := entry i
    have cp : 0 < c := (mem_Icc.mp hc).1
    exact left_ne_zero_of_mul (show col t y i * W ≠ 0 by rw [h]; positivity)
  · intro i j
    obtain ⟨c,hc,h⟩ := entry i
    obtain ⟨d,hd,g⟩ := entry j
    refine mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,?_⟩
    change (c:ℝ)/d = _
    rw [← h,← g,mul_div_mul_right _ _ wp.ne']
    rfl

/-- The second directions can have arbitrarily many more distinct
slope-direction pairs than the size of *any* of their ratio images.
A common scale is chosen only after fixing the finite list of primes. -/
theorem rational_pool (K : ℝ) :
    ∃ (B : Finset (ℝ × ℝ)) (A : Finset ℝ), K * A.card < B.card ∧ A.Nonempty ∧
      (B.image Prod.fst).card ≤ A.card ∧
      ∀ b ∈ B, (0 < b.1 ∧ b.1 < 1/2) ∧ (∀ i, col b.1 b.2 i ≠ 0) ∧
        ∀ i j, ratio i j b.1 b.2 ∈ A := by
  obtain ⟨P,large⟩ := prime_pool (1600*K)
  let rows (p : Nat.Primes) := Ico 1 (p:ℕ)
  let R := P.sigma rows
  let m := R.card + ∑ p ∈ P, 10*(p:ℕ)
  obtain ⟨n,hn,window⟩ := alphabet_window m
  let A := alphabet n
  have ap : 0 < A.card := (show 0 < n by omega).trans_le (alphabet_size n).1
  let D (p : Nat.Primes) := alphabet (n / (10*(p:ℕ)))
  let S := P.sigma (fun p => rows p ×ˢ D p)
  let f (a : Σ _ : Nat.Primes, ℕ × ℝ) := (slope a.1 a.2.1,shift a.2.2)
  let B := S.image f
  have inj : Set.InjOn f (S : Set _) := by
    rintro ⟨p,u,x⟩ h ⟨q,v,y⟩ g e
    obtain ⟨hu,hx⟩ := mem_product.mp (mem_sigma.mp h).2
    obtain ⟨hv,hy⟩ := mem_product.mp (mem_sigma.mp g).2
    obtain ⟨rfl,rfl⟩ := slope_inj hu hv (congrArg Prod.fst e)
    have eq := shift_inj (n:=n/(10*(p:ℕ))) hx hy (congrArg Prod.snd e)
    rw [show x = y from eq]
  refine ⟨B,A,?_,card_pos.mp ap,?_,?_⟩
  · unfold B
    rw [card_image_of_injOn inj]
    unfold S
    rw [card_sigma,Nat.cast_sum]
    have goal : K * A.card < (∑ p ∈ P, 1/((p:ℕ):ℝ)) * ((A.card:ℝ)/1600) := by
      linarith only [mul_lt_mul_of_pos_right large (show 0 < (A.card:ℝ) by positivity)]
    refine goal.trans_le ?_
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    let v : ℕ := p
    have pos : 0 < v := p.property.pos
    have vl : 2 ≤ v := p.property.two_le
    have d : 10*v ≤ m := le_trans (single_le_sum (f:=fun p : Nat.Primes => 10*(p:ℕ))
      (fun _ _ => Nat.zero_le _) hp) (Nat.le_add_left _ _)
    have lower : (A.card:ℝ) ≤ 800 * (v:ℝ)^2 * (D p).card := by
      have h := window _ (by positivity) d
      push_cast at h
      convert h using 1
      ring
    rw [card_product,Nat.cast_mul]
    have rows2 : (v:ℝ) ≤ 2 * ((rows p).card:ℝ) := by
      have : v ≤ 2 * (rows p).card := by unfold rows v at *; rw [Nat.card_Ico]; omega
      exact_mod_cast this
    change 1/(v:ℝ) * _ ≤ _
    rw [one_div,inv_mul_le_iff₀ (by positivity),div_le_iff₀ (by norm_num)]
    linarith only [lower,mul_le_mul_of_nonneg_right rows2
      (show 0 ≤ (v:ℝ) * (D p).card by positivity)]
  · have sub : B.image Prod.fst ⊆ R.image (fun s => slope s.1 s.2) := by
      intro t ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      obtain ⟨⟨p,u,x⟩,h,rfl⟩ := mem_image.mp hb
      obtain ⟨hp,hux⟩ := mem_sigma.mp h
      exact mem_image.mpr ⟨⟨p,u⟩,mem_sigma.mpr ⟨hp,(mem_product.mp hux).1⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans ((Nat.le_add_right R.card _).trans
      (hn.le.trans (alphabet_size n).1)))
  · intro b hb
    obtain ⟨⟨p,u,x⟩,h,rfl⟩ := mem_image.mp hb
    obtain ⟨hu,hx⟩ := mem_product.mp (mem_sigma.mp h).2
    exact ⟨slope_range p hu,bounded_col p hu hx⟩

end
end MatrixCompletion.Nonadaptive.Four
