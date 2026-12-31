import Fast.RectSVD
import Fast.RectCoreEntries
import Fast.SharpDetBase

/-!
# Row and column spaces of a rectangular iterate
The rank is the dimension of the row span. For a subspace P the
squared norm of coordinate i restricted to its unit sphere is the i-th
leverage score. The bounds below also apply to a zero-dimensional P.
-/
noncomputable section
namespace Fast.Rect
open Module Finset Recovery Isometry Transport
open MatrixCompletion (CompactSVD Incoherent)
variable {a b n r : ℕ} (u : Fin a ↪ Fin n) (v : Fin b ↪ Fin n)
    {M : MatrixCompletion.Mat a b} {μ : ℝ}

def line (X : ArrayM a b) (i : Fin a) : Row b := WithLp.toLp 2 fun j => X (i,j)
def trans (X : ArrayM a b) : ArrayM b a := WithLp.toLp 2 fun i => X (i.2,i.1)
def space (X : ArrayM a b) := Submodule.span ℝ (Set.range (line X))
def dimension (X : ArrayM a b) := finrank ℝ (space X)

theorem embed_line (X : ArrayM a b) (i : Fin a) :
    embed v (line X i) = row (pad u v X) (u i) := by
  ext j
  change embed v (line X i) j = pad u v X (u i,j)
  by_cases hj : j ∈ Set.range v
  · obtain ⟨k,rfl⟩ := hj
    rw [embed_apply,pad_entry]
    rfl
  rw [embed_outside v _ hj,pad_outside u v _ (not_right u v hj)]

theorem space_map (X : ArrayM a b) :
    (space X).map (embed v).toLinearMap = rowSpace (pad u v X) := by
  unfold space rowSpace
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨u i,(embed_line u v X i).symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ Set.range u
  · obtain ⟨k,rfl⟩ := hi
    exact Submodule.subset_span ⟨_,⟨k,rfl⟩,embed_line u v X k⟩
  have he : row (pad u v X) i = 0 := by
    ext j
    exact pad_outside u v _ (not_left u v hi)
  rw [he]
  exact Submodule.zero_mem _

theorem rank_pad (X : ArrayM a b) : Recovery.rank (pad u v X) = dimension X := by
  have hi : Function.Injective (embed v).toLinearMap := by
    intro x y h
    ext i
    simpa using congrArg (fun z : Row n => z (v i)) (show embed v x = embed v y from h)
  unfold Recovery.rank dimension
  rw [← space_map]
  exact ((space X).equivMapOfInjective _ hi).finrank_eq.symm

theorem rows_mem (X : ArrayM a b) {z : Row b} (hz : z ∈ space X) :
    embed v z ∈ spanAt (rows n) (pad u v X) := by
  change embed v z ∈ rowSpace (pad u v X)
  rw [← space_map]
  exact Submodule.mem_map_of_mem hz

theorem cols_mem (X : ArrayM a b) {z : Row a} (hz : z ∈ space (trans X)) :
    embed u z ∈ spanAt (cols n) (pad u v X) := by
  have h : space (trans X) ≤
      (spanAt (cols n) (pad u v X)).comap (embed u).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have e : fiber (cols n) (pad u v X) (v j) = embed u (line (trans X) j) := by
      ext i
      change pad u v X (i,v j) = embed u (line (trans X) j) i
      by_cases hi : i ∈ Set.range u
      · obtain ⟨k,rfl⟩ := hi
        rw [embed_apply,pad_entry]
        rfl
      rw [embed_outside u _ hi,pad_outside u v _ (not_left u v hi)]
    exact Submodule.subset_span ⟨v j,e⟩
  exact h hz

def Control (n : ℕ) (μ : ℝ) (A : MatrixCompletion.Mat a r)
    (P : Submodule ℝ (Row a)) : Prop :=
  ∀ z ∈ P, ‖z‖ = 1 → ∀ i, |z i|^2 ≤ 4 * max (1/(n:ℝ)) (∑ j, A i j ^ 2) ∧
    |z i|^2 ≤ 4 * μ * r / a

theorem control_of_bound (hn : a ≤ n) (ha : 0 < a) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    {A : MatrixCompletion.Mat a r} {P : Submodule ℝ (Row a)}
    (inc : ∀ i, (∑ j, A i j ^ 2) ≤ μ*r/a)
    (hc : ∀ z ∈ P, ‖z‖ = 1 → ∀ i, |z i|^2 ≤ 4 * max (1/(n:ℝ)) (∑ j, A i j ^ 2)) :
    Control n μ A P := by
  intro z hz hu i
  refine ⟨hc z hz hu i,(hc z hz hu i).trans ?_⟩
  have h₁ : (1:ℝ)/n ≤ μ*r/a := by
    refine (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hn)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact one_le_mul_of_one_le_of_one_le hμ (by exact_mod_cast hr)
  exact (mul_le_mul_of_nonneg_left (max_le h₁ (inc i))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem control_of_pad {A : MatrixCompletion.Mat a r} {P : Submodule ℝ (Row a)}
    {B : Entry n ≃ Entry n} {Y : Mat n} (hn : a ≤ n) (ha : 0 < a)
    (hr : 1 ≤ r) (hμ : 1 ≤ μ) (inc : ∀ i, (∑ j, A i j ^ 2) ≤ μ*r/a)
    (hp : ∀ z ∈ P, embed u z ∈ spanAt B Y) (hc : SharpDet.Leverage (extend u A) B Y) :
    Control n μ A P := by
  refine control_of_bound hn ha hr hμ inc ?_
  intro z hz hu i
  simpa using hc _ (hp z hz) ((embed_ortho u z).trans hu) (u i)

end Fast.Rect
