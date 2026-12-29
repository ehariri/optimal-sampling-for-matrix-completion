import MatrixCompletion.FrExponentFrame
import MatrixCompletion.FrUnitBase
import MatrixCompletion.CutFinite

/-! # Weighted tests with translated observation classes -/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m k f : ℕ} {Δ B : ℝ} {w : Weight n m} {δ : ℝ}

abbrev Config (R : FrRotations f Δ B) (n m : ℕ) := V n m → R.Λ

variable (R : FrRotations f Δ B) (hn : 2 ≤ n) (hm : 2 ≤ m)

def label (x : Config R n m) : V n m → ℂ := R.a ∘ x

def key (x : Config R n m) := code (label R x)

def picture (x : Config R n m) := model hn hm (key R x) (label R x)

def reading (Ω : Sample n m) (x : Config R n m) :=
  (key R x,sampleProj Ω (picture R hn hm x))

theorem picture_inj {x y : Config R n m} (ek : key R x = key R y)
    (e : picture R hn hm x = picture R hn hm y) : x = y := by
  unfold picture at e
  rw [← ek] at e
  have h := recover hn hm (x:=label R x) (y:=label R y) (fun _ => R.norm _) e
  exact funext fun a => R.inj (congrFun h a)

/-- Allocation at a fixed size may be shared over all Gram classes. The
local bound is for every finite set with one Gram and one observation. -/
theorem allocation (hw : IsLaw w) (hu : δ < 1) (ok : ∀ z, Solves 2 δ z w)
    (G : Finset (Config R n m)) :
    ∃ p : Config R n m → Sample n m → ℝ, (∀ x Ω, 0 ≤ p x Ω) ∧
      (∀ x ∈ G, 1-δ ≤ ∑ Ω, p x Ω) ∧
      ∀ Ω, ∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, reading R hn hm Ω x = reading R hn hm Ω y) →
        ∑ x ∈ S, p x Ω ≤ w Ω := by
  let X := picture R hn hm
  let F (z : ℂ × ℂ) := (G.filter (fun x => key R x = z)).image X
  have good (z) : InProfile 2 (profile hn hm z) (F z) := by
    intro Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    rw [← (mem_filter.mp hx).2]
    exact valid hn hm (x:=label R x) (fun _ => R.norm _)
  choose a nn row col using fun z => cut_finite (F z) w (1-δ) hw (sub_pos.mpr hu).le
    (fun _ sub => (ok (profile hn hm z)).cut _ (fun Y hY => good z Y (sub hY)))

  refine ⟨fun x => a (key R x) (X x),fun _ _ => nn _ _ _,fun x hx =>
    row _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)),?_⟩
  intro Ω S _ same
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [sum_empty]
    exact hw.1 _
  have eq (y) (hy : y ∈ S) : key R y = key R x := congrArg Prod.fst (same _ hy _ hx)
  have inj : Set.InjOn X S := fun y hy z hz e =>
    picture_inj R hn hm ((eq _ hy).trans (eq _ hz).symm) e
  calc
    _ = ∑ y ∈ S, a (key R x) (X y) Ω := sum_congr rfl fun y hy => by dsimp only; rw [eq _ hy]
    _ = ∑ Y ∈ S.image X, a (key R x) Y Ω := by rw [sum_image inj]
    _ ≤ _ := by
      refine col _ _ (sampleProj Ω (X x)) _ ?_
      intro Y hY
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
      exact congrArg Prod.snd (same _ hy _ hx)

/-- Charge each translated assignment and code at most once. The maps may
leave the support and may change the score vectors. -/
theorem charge {α β γ ζ ι : Type} [DecidableEq ζ]
    {p : α → ℝ} {u : γ → ℝ} {c : ℝ} {G : Finset α} {A : Finset γ} {T : Finset β}
    {obs : α → ι} {enc : α → ζ} (D : α → β → γ)
    (nn : ∀ z, 0 ≤ u z) (support : ∀ z, z ∉ A → u z = 0)
    (cap : ∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, obs x = obs y) → ∑ x ∈ S, p x ≤ c)
    (inj : ∀ x ∈ G, ∀ i ∈ T, ∀ j ∈ T, D x i = D x j → i = j)
    (collision : ∀ x ∈ G, ∀ y ∈ G, ∀ i ∈ T, ∀ j ∈ T, enc x = enc y →
      D x i = D y j → obs x = obs y) :
    (∑ x ∈ G, ∑ i ∈ T, p x * u (D x i)) ≤
      (G.image enc).card * c * ∑ z ∈ A, u z := by
  let P := G ×ˢ T
  let g (a : α × β) := (enc a.1,D a.1 a.2)
  let Q := P.filter (fun a => (g a).2 ∈ A)
  let R := G.image enc ×ˢ A
  have maps (a) (ha : a ∈ Q) : g a ∈ R :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  let cost (a : α × β) := p a.1 * u (g a).2
  have total : (∑ a ∈ Q, cost a) = ∑ a ∈ P, cost a := by
    apply sum_filter_of_ne
    intro a _ h
    by_contra bad
    exact h (by simp [cost,support _ bad])

  calc
    _ = ∑ a ∈ P, cost a := (sum_product G T cost).symm
    _ = ∑ z ∈ R, ∑ a ∈ Q with g a = z, cost a := total.symm.trans (sum_fiberwise_of_maps_to maps cost).symm
    _ ≤ ∑ z ∈ R, c * u z.2 := by
      refine sum_le_sum fun z _ => ?_
      let F := Q.filter (fun a => g a = z)
      have mem {a} (ha : a ∈ F) : a.1 ∈ G ∧ a.2 ∈ T :=
        mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1
      have eq {a b} (ha : a ∈ F) (hb : b ∈ F) : g a = g b :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      have one : Set.InjOn (Prod.fst : α × β → α) F := by
        intro a ha b hb e
        refine Prod.ext e (inj _ (mem ha).1 _ (mem ha).2 _ (mem hb).2 ?_)
        have h : D a.1 a.2 = D b.1 b.2 := congrArg Prod.snd (eq ha hb)
        rw [← e] at h
        exact h
      have sub : F.image Prod.fst ⊆ G := by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact (mem ha).1
      have same : ∀ x ∈ F.image Prod.fst, ∀ y ∈ F.image Prod.fst, obs x = obs y := by
        intro x hx y hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
        exact collision _ (mem ha).1 _ (mem hb).1 _ (mem ha).2 _ (mem hb).2
          (congrArg Prod.fst (eq ha hb)) (congrArg Prod.snd (eq ha hb))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap _ sub same) (nn _))
      rw [sum_image one,sum_mul]
      refine le_of_eq (sum_congr rfl fun a ha => ?_)
      simp only [cost,(mem_filter.mp ha).2]
    _ = _ := by
      simp only [R,sum_product,← mul_sum,sum_const,nsmul_eq_mul,mul_assoc]
      ring

/-- Average a bound on individual masks, allowing the family of score
classes to depend on the arithmetic degree. -/
theorem test (hw : IsLaw w) (hu : δ < 1) (ok : ∀ z, Solves 2 δ z w)
    (fixed : Fixed w k) (G : Finset (Config R n m)) {u : Config R n m → ℝ}
    (nn : ∀ x, 0 ≤ u x) {M L : ℝ}
    (mask : ∀ Ω : Sample n m, Ω.card = k → ∀ p : Config R n m → ℝ, (∀ x, 0 ≤ p x) →
      (∀ S ⊆ G, (∀ x ∈ S, ∀ y ∈ S, reading R hn hm Ω x = reading R hn hm Ω y) →
          ∑ x ∈ S, p x ≤ w Ω) →
        ∑ x ∈ G, p x * u x ≤ w Ω * L)
    (mass : 0 < ∑ x ∈ G, u x) (limit : L ≤ M * ∑ x ∈ G, u x) :
    1-δ ≤ M := by
  obtain ⟨a,lo,dem,sup⟩ := allocation R hn hm hw hu ok G
  refine (mul_le_mul_iff_left₀ mass).mp ?_
  calc
    _ ≤ ∑ x ∈ G, (∑ Ω, a x Ω) * u x := by
      rw [mul_sum]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (dem _ hx) (nn _)
    _ = ∑ Ω, ∑ x ∈ G, a x Ω * u x := by simp_rw [sum_mul]; rw [sum_comm]
    _ ≤ ∑ Ω, w Ω * L := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases h : w Ω = 0
      · rw [h,zero_mul]
        refine sum_nonpos fun x hx => mul_nonpos_of_nonpos_of_nonneg ?_ (nn _)
        simpa [h] using sup Ω {x} (singleton_subset_iff.mpr hx) (by simp)
      exact mask _ (fixed _ h) _ (fun _ => lo _ _) (sup _)
    _ = L := by rw [← sum_mul,hw.2,one_mul]
    _ ≤ _ := limit

end
end MatrixCompletion.Nonadaptive.Frontier
