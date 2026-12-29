import MatrixCompletion.HigherEntryLayout

/-! # A tall integer grid observed through column blocks -/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Matrix Leverage Grid

variable {n m r h d w s B : ℕ}
variable (L : Layout n m r h d w s) (σ : Perm s)

private def padded (x : Arr h d B) := raw x * (coord L.pad).transpose

private theorem pad_raw (x : Arr h d B) (u : Fin h) (v : Fin d) :
    padded L x u (Fin.castLE L.pad v) = ((x u v).val:ℝ) :=
  coord_right L.pad _ _ _

private theorem pad_gram_eq {a x : Arr h d B}
    (g : (raw x).transpose * raw x = (raw a).transpose * raw a) :
    (padded L x).transpose * padded L x = (padded L a).transpose * padded L a := by
  simp only [padded,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (raw x).transpose,g]
  simp only [Matrix.mul_assoc]

private theorem pad_norm (x : Arr h d B) (i : Fin h) :
    ∑ j, (padded L x i j)^2 = ∑ j, (raw x i j)^2 := by
  have eq : padded L x * (padded L x).transpose = raw x * (raw x).transpose := by
    unfold padded
    rw [Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (coord L.pad).transpose, coord_gram, Matrix.one_mul]
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using congrFun (congrFun eq i) i

private def Y (C : Mat r r) (x : Arr h d B) : Mat n r :=
  fun i => Sum.elim (padded L x) C (L.e.symm i)

private def X (C : Mat r r) (x : Arr h d B) := Y L C x * (W L σ).transpose

private theorem gramY (C : Mat r r) (x : Arr h d B) :
    (Y L C x).transpose * Y L C x =
      (padded L x).transpose * padded L x + C.transpose * C := by
  ext i j
  let P := Sum.elim (padded L x) C
  change (∑ k, P (L.e.symm k) i * P (L.e.symm k) j) = _
  rw [L.e.symm.sum_comp (fun k => P k i * P k j), Fintype.sum_sum_type]
  rfl

private theorem X_entry (C : Mat r r) (x : Arr h d B) (i : Fin h) (a : Fin d)
    {j : Fin m} (hj : j ∈ slice L σ (Fin.castLE L.pad a)) :
    X L σ C x (row L i) j = ((x i a).val:ℝ) := by
  rw [X,read_row L σ hj]
  simp [Y,row,pad_raw]

private theorem X_inj (C : Mat r r) (hw : 0 < w) :
    Function.Injective (X L σ C (B:=B)) := by
  intro x y eq
  funext i a
  apply Fin.ext
  have pos : 0 < (slice L σ (Fin.castLE L.pad a)).card := by
    simpa only [slice,card_map,L.size] using hw
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have h := congrFun (congrFun eq (row L i)) j
  rw [X_entry L σ C x i a hj,X_entry L σ C y i a hj] at h
  exact_mod_cast h

def seen (Ω : Sample n m) : Finset (Fin (d*h)) :=
  univ.filter (fun i => ¬ Disjoint Ω (block L σ i))

private theorem same_projection (C : Mat r r) (Ω : Sample n m) {x y : Arr h d B}
    (agree : ∀ i ∈ seen L σ Ω, x (idx d h i).2 (idx d h i).1 =
      y (idx d h i).2 (idx d h i).1) :
    sampleProj Ω (X L σ C x) = sampleProj Ω (X L σ C y) := by
  ext i j
  by_cases obs : (i,j) ∈ Ω
  case neg => simp [sampleProj,obs]
  simp only [sampleProj, if_pos obs,X,Matrix.mul_apply,Matrix.transpose_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases hit : j ∈ slice L σ a
  case neg => simp [W,hit]
  suffices Y L C x i a = Y L C y i a by rw [this]
  cases eq : L.e.symm i with
  | inr b => simp [Y,eq]
  | inl u =>
    simp only [Y,eq,Sum.elim_inl]
    by_cases ha : ∃ v, a = Fin.castLE L.pad v
    case neg =>
      push_neg at ha
      simp [padded, Matrix.mul_apply,coord,ha]
    obtain ⟨v,rfl⟩ := ha
    let l := (idx d h).symm (v,u)
    have roweq : row L u = i := by rw [row,← eq,L.e.apply_symm_apply]
    have mem : (i,j) ∈ block L σ l := by simp [block,l,roweq,hit]
    have z := agree l (mem_filter.mpr ⟨mem_univ _,fun hd => disjoint_left.mp hd obs mem⟩)
    have e : x u v = y u v := by simpa [l] using z
    rw [pad_raw,pad_raw,e]

private theorem X_count (C : Mat r r) (Ω : Sample n m) (F : Finset (Arr h d B)) :
    ((F.image (X L σ C)).image (sampleProj Ω)).card ≤ B^(seen L σ Ω).card := by
  let code (x : Arr h d B) (i : ↥(seen L σ Ω)) := x (idx d h i.val).2 (idx d h i.val).1
  rw [image_image]
  let decode (c : ↥(seen L σ Ω) → Fin B) : Mat n m :=
    if h : ∃ x, code x = c then sampleProj Ω (X L σ C h.choose) else 0
  calc
    _ ≤ (univ : Finset (↥(seen L σ Ω) → Fin B)).card := by
      apply card_le_card_of_surjOn decode
      intro M hM
      obtain ⟨x,_,rfl⟩ := mem_image.mp hM
      refine ⟨code x,mem_univ _,?_⟩
      have ex : ∃ y, code y = code x := ⟨x,rfl⟩
      rw [show decode (code x) = sampleProj Ω (X L σ C ex.choose) from dif_pos ex]
      exact same_projection L σ C Ω fun i hi => congrFun ex.choose_spec ⟨i,hi⟩
    _ = _ := by simp

def loss (d h : ℕ) := 2*(Fintype.card (Upper d)+h)
def codeCost (d h : ℕ) := (h+d+1)^(Fintype.card (Upper d)+h)

private def normalized {u : ℕ} (t : ℝ) (A : Mat u r) : Mat u r := (√t)⁻¹ • A

open private norm_gram norm_reconstruct from MatrixCompletion.GridTall in
theorem grid (hw : 0 < w) (hb : 0 < B) :
    ∃ z : Scores n m, ∀ σ : Perm s, ∃ G : Finset (Mat n m),
      InProfile r z G ∧ B^(d*h) ≤ codeCost d h * B^(loss d h) * G.card ∧
      ∀ Ω, (G.image (sampleProj Ω)).card ≤ B^(seen L σ Ω).card := by
  obtain ⟨a,F,size,gram,norm⟩ := fiber h d hb
  have sym : ((padded L a).transpose * padded L a).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self (padded L a)
  obtain ⟨t,C,tp,fill⟩ := complete _ sym
  let z : Scores n m :=
    (fun i => ∑ j, (normalized t (Y L C a) i j)^2,
      fun j => (√(w:ℝ))⁻¹^2 * (if j ∈ univ.map L.col then 1 else 0))
  refine ⟨z,fun σ => ⟨F.image (X L σ C),?_,?_,fun Ω => X_count L σ C Ω F⟩⟩
  · intro M hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have g : (Y L C x).transpose * Y L C x = t • (1 : Mat r r) := by
      rw [gramY,pad_gram_eq L (gram x hx),fill]
    have wp : 0 < (w:ℝ) := by positivity
    have eq : X L σ C x = normalized t (Y L C x) *
        (Matrix.diagonal (fun _ => √t * √(w:ℝ)) : Mat r r) * (normalized (w:ℝ) (W L σ)).transpose := by
      have dd : Matrix.diagonal (fun _ : Fin r => √t * √(w:ℝ)) =
          Matrix.diagonal (fun _ => √t) * Matrix.diagonal (fun _ => √(w:ℝ)) :=
        (Matrix.diagonal_mul_diagonal _ _).symm
      have a1 : normalized t (Y L C x) * Matrix.diagonal (fun _ => √t) = Y L C x :=
        norm_reconstruct tp _
      have a2 : normalized (w:ℝ) (W L σ) * Matrix.diagonal (fun _ => √(w:ℝ)) = W L σ :=
        norm_reconstruct wp _
      rw [dd,← Matrix.mul_assoc,a1,Matrix.mul_assoc,
        ← Matrix.diagonal_transpose (fun _ : Fin r => √(w:ℝ)),← Matrix.transpose_mul,
        a2]
      rfl
    let S : CompactSVD (X L σ C x) r := ⟨_,_,_,norm_gram tp _ g,
      norm_gram wp _ (gramW L σ),fun _ => by positivity,eq⟩
    refine ⟨S,Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
    · change (∑ j, (normalized t (Y L C x) i j)^2) = ∑ j, (normalized t (Y L C a) i j)^2
      simp only [normalized,Matrix.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
      cases ei : L.e.symm i with
      | inl u => simp [Y,ei,pad_norm,norm x hx]
      | inr b => simp [Y,ei]
    · change (∑ a, (normalized (w:ℝ) (W L σ) j a)^2) = _
      simp only [z,normalized,Matrix.smul_apply,smul_eq_mul,mul_pow,← mul_sum,scoreW]
  · rw [card_image_of_injective _ (X_inj L σ C hw)]
    exact size

end
end MatrixCompletion.Nonadaptive.Tall
