import MatrixCompletion.HigherDetTurn

/-! # Deterministic masks at positive success for ranks at least three -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

namespace HigherDet
variable {n m r g h : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}
  {δ : ℝ} {z : Scores n m} {Ω : Sample n m}

theorem realized (hg : 0 < g) (hh : 0 < h) (cs : S.card = r*g) (ct : T.card = r*h) :
    Realized r (rowScores S g,rowScores T h) := by
  obtain ⟨u,_⟩ := place cs ∅ S (by rfl) (by simp)
  obtain ⟨v,_⟩ := place ct ∅ T (by rfl) (by simp)
  let X := base u * (base v).transpose
  let P : CompactSVD X r :=
    ⟨base u,base v,fun _ => 1,base_gram u hg,base_gram v hh,fun _ => one_pos,by simp [X]⟩
  exact ⟨X,P,Prod.ext (funext (base_energy u)) (funext (base_energy v))⟩

/-- A common observation can support at most the reciprocal of the
guaranteed success probability in distinct compatible targets. -/
theorem ambiguity {ι : Type} (ok : Solves r δ z (point Ω)) (I : Finset ι)
    (F : ι → Mat n m) (inj : Function.Injective F)
    (good : ∀ t ∈ I, ∃ P : CompactSVD (F t) r, scores P = z)
    (same : ∀ s t, sampleProj Ω (F s) = sampleProj Ω (F t)) :
    (1-δ)*(I.card:ℝ) ≤ 1 := by
  have hz : ∀ X ∈ I.image F, ∃ P : CompactSVD X r, scores P = z := by
    intro X hX
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hX
    exact good t ht
  have h := ok.cut (I.image F) hz
  rw [card_image_of_injective _ inj] at h
  simp only [point,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at h
  apply h.trans
  have one : ((I.image F).image (sampleProj Ω)).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨X,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy'
    exact same x y
  exact_mod_cast one

theorem two_impossible (hr : 2 ≤ r) (hg : 0 < g) (hh : 0 < h)
    (cs : S.card = r*g) (ct : T.card = r*h) (hu : δ < 1)
    (ok : Solves r δ (rowScores S g,rowScores T h) (point Ω))
    (two : ∃ L ⊆ S, 2 ≤ L.card ∧ ∀ i ∈ L, 2*(observed Ω {i}).card + 2*h ≤ T.card) :
    False := by
  obtain ⟨F,inj,good,same⟩ := family hr hg hh cs ct Ω two
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(1-δ))
  obtain ⟨I,sub,size⟩ := (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).exists_subset_card_eq L
  have bound := ambiguity ok I F inj (fun t ht => good t (sub ht))
    (fun s t => (same s).trans (same t).symm)
  rw [size,mul_comm] at bound
  exact (not_le.mpr ((div_lt_iff₀ (sub_pos.mpr hu)).mp hL)) bound
end HigherDet
open HigherDet
variable {n m r : ℕ} {δ b : ℝ}

/-- A deterministic plan below this cost fails on a common score
profile even if the decoder is allowed arbitrarily small positive success. -/
theorem higher_det_lower (hr : 3 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hu : δ < 1)
    (feas : Feasible .deterministic n m r δ b) : (↑(n*m):ℝ)/16 ≤ b := by
  obtain ⟨g,S,hg,cs,hn,_⟩ := active (by omega : 0 < r) (hrm.trans hmn)
  obtain ⟨h,T,hh,ct,_,hm⟩ := active (by omega : 0 < r) hrm
  obtain ⟨k,plan⟩ := feas
  obtain ⟨w,_,allow,cost,ok⟩ := plan _ (realized hg hh cs ct)
  obtain ⟨Ω,rfl⟩ := (show ∃ Ω, w = point Ω from allow)
  rw [point_cost] at cost
  by_contra! low
  have small : 16*Ω.card < n*m := by
    exact_mod_cast (show (16:ℝ)*Ω.card < ↑(n*m) by linarith only [low,cost])
  exact two_impossible (by omega : 2 ≤ r) hg hh cs ct hu ok
    (cheap hr hg hh cs ct hn hm Ω small)

theorem higher_det_all (hr : 3 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ < 1) :
    (↑(n*m):ℝ)/16 ≤ budget .deterministic n m r δ ∧
      budget .deterministic n m r δ ≤ ↑(n*m) := by
  have upper := full_feasible .deterministic (by omega : 0 < n) (by omega : 0 < m) r hd
  have lb : ∀ x ∈ {x | Feasible .deterministic n m r δ x}, (↑(n*m):ℝ)/16 ≤ x :=
    fun _ hx => higher_det_lower hr hrm hmn hu hx
  exact ⟨le_csInf ⟨_,upper⟩ lb,csInf_le ⟨_,fun x hx => lb x hx⟩ upper⟩

end
end MatrixCompletion.Nonadaptive
