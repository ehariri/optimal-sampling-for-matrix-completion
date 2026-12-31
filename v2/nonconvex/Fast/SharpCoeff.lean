import Fast.SharpDetBase
import Fast.SumsInputs

/-!
# Simultaneous normalized coordinate tests
A pointwise choice of scale is used in each ordered forest. The same
finite list of starting scales and comparison windows suffices. There
is no conditioning on the realized initial norm or on the trajectory.
-/
noncomputable section
namespace Fast.SharpCoeff
open Finset Fast.Recovery Fast.Comparison Fast.Isometry Fast.Numerics Fast.Windows
open Fast.Coefficients
open scoped Classical
variable {n r K : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {p C θ η : ℝ} {X : Family n K} {R : Updates n}

def radius (S : MatrixCompletion.CompactSVD M r) (left : Bool) (i : Fin n) :=
  if left then SharpDet.scale S.U i else SharpDet.scale S.V i

def test (S : MatrixCompletion.CompactSVD M r) (p : ℝ) (X : Family n K)
    (a : ℝ) (k d j : ℕ) (left : Bool) (i : Fin n) (Ω : Finset (Entry n)) :=
  frameValue S (weights Ω p) (radius S left i) (X Ω a k) j d left (.inr (.inr i))

structure Pinned (S : MatrixCompletion.CompactSVD M r) (p C θ : ℝ)
    (X : Family n K) (R : Updates n) : Prop where
  valid : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ Ω, (R Ω a).Valid (X Ω a)
  frame : ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → ∀ s : Shape,
    0 < s.roots → s.degree ≤ K → ∀ left i,
    Term p Gevrey.alpha C Raw.B θ n (order K s.degree) 1 s (fun Ω =>
      frameShape S (weights Ω p) (radius S left i) ((R Ω a).eval k) s.roots left (.inr (.inr i)) s)

theorem Pinned.expansion (h : Pinned S p C θ X R)
    {a : ℝ} {k : ℕ} (ha : (a,k) ∈ casesList (vector M) S.σ K)
    {d j : ℕ} (hj : 0 < j) (hd : d ≤ K) (left : Bool) (i : Fin n) :
    Coefficients.Expansion p Gevrey.alpha C Raw.B θ n (order K d) 1 d
      (test S p X a k d j left i) := by
  refine ⟨Shape.forests j d,
    fun s Ω => frameShape S (weights Ω p) (radius S left i) ((R Ω a).eval k)
      j left (.inr (.inr i)) s, fun _ hs => (Shape.mem_forests.mp hs).1,?_,?_⟩
  · intro s hs
    obtain ⟨he,hr⟩ := Shape.mem_forests.mp hs
    have ht := h.frame a k ha s (hj.trans_eq hr.symm) (he.le.trans hd) left i
    rw [he,hr] at ht
    exact ht
  · intro Ω
    exact frame_sum (h.valid a k ha Ω) _ _ k j hd left (.inr (.inr i))

abbrev Index (n K : ℕ) := Fin K × Fin K × Bool × Fin n

theorem card (hn : 16 ≤ n) (hk : K ≤ n) :
    Fintype.card (Index n K) ≤ n^4 := by
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ n*(n*(n*n)) := by gcongr; omega
    _ = n^4 := by ring

theorem Pinned.listed (h : Pinned S p C θ X R) (hr : Rates p Gevrey.alpha C Raw.B θ)
    (hn : 16 ≤ n) (hrank : r ≤ n) (hK : cutoff n ≤ K) (hK' : K ≤ n)
    (hη : 0 < η) (hs : 32*C^2*Raw.B^2*θ ≤ η) :
    MaskAverage.probability p (fun Ω => ¬ SharpDet.Listed S η X Ω) ≤ 1/(n:ℝ)^20 := by
  let cases := casesList (vector M) S.σ K
  have hc : (cases ×ˢ (univ : Finset (Index n K))).card ≤ n^10 := by
    rw [card_product,card_univ]
    exact (Nat.mul_le_mul (casesList_card_large _ _ hn hrank hK')
      (card hn hK')).trans_eq (pow_add n 6 4).symm
  refine simultaneous hr (by omega) hK hη hs _ hc (fun z => z.2.1.val+1) (fun _ => 1)
    (fun z => test S p X z.1.1 z.1.2 (z.2.1.val+1) (z.2.2.1.val+1) z.2.2.2.1 z.2.2.2.2)
    (fun z _ => ⟨Nat.succ_pos _,z.2.1.isLt,Nat.one_pos⟩) ?_ ?_
  · intro z hz
    exact h.expansion (mem_product.mp hz).1 (Nat.succ_pos _) z.2.1.isLt _ _
  intro Ω hall a k hak
  have hb (d j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) (hd : d ≤ K) (left : Bool) (i : Fin n) :
      test S p X a k d j left i Ω ≤ η^d := by
    obtain _|d := d
    · omega
    obtain _|j := j
    · omega
    have hh := hall ((a,k),⟨d,hd⟩,⟨j,by omega⟩,left,i)
      (mem_product.mpr ⟨hak,mem_univ _⟩)
    simpa [Gain.root] using (le_abs_self _).trans hh
  exact ⟨fun i j hj d hjd hd => hb d j hj hjd hd true i,
    fun i j hj d hjd hd => hb d j hj hjd hd false i⟩

end Fast.SharpCoeff
