import Fast.Lower.RectBase

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.RectStack`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Independently signed groups on the long side of a rectangle -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical

/-- Put the remainder into one group. All the other groups have exactly r rows. -/
private theorem group_sizes {L r : ℕ} (hr : 0 < r) (hrL : r ≤ L) :
    ∃ d : Fin (L/r) → ℕ, (∀ i, r ≤ d i ∧ d i < 2*r) ∧ ∑ i, d i = L := by
  let z : Fin (L/r) := ⟨0, Nat.div_pos hrL hr⟩
  refine ⟨fun i => r + if i = z then L%r else 0, ?_, ?_⟩
  · intro i
    have rem := Nat.mod_lt L hr
    dsimp only
    split <;> omega
  · simp [sum_add_distrib, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private def direction (b : Bool) : ℝ := if b then -1 else 1

private theorem direction_sq (b : Bool) : (direction b)^2 = 1 := by
  cases b <;> norm_num [direction]

/-- Scaling a signed orthonormal group by the square root of its weight
multiplies its column Gram matrix by that weight. -/
private theorem group_gram {d r : ℕ} (U : Mat d r) (gram : U.transpose * U = 1)
    (w : ℝ) (hw : 0 ≤ w) (b : Fin r → Bool) (j l : Fin r) :
    (∑ a, (√w * direction (b j) * U a j) * (√w * direction (b l) * U a l)) =
      w * (1 : Mat r r) j l := by
  have h : ∑ a, U a j * U a l = (1 : Mat r r) j l :=
    congrFun (congrFun gram j) l
  simp_rw [mul_mul_mul_comm (√w * direction (b j)) _ (√w * direction (b l))]
  rw [← mul_sum,h]
  by_cases eq : j = l
  · subst l
    rw [← sq, mul_pow, direction_sq, Real.sq_sqrt hw, mul_one]
  · simp [eq]

private theorem group_leverage {L d r : ℕ} (hd : 0 < d) (U : Mat d r)
    (lev : ∀ a, ∑ j, (U a j)^2 ≤ (r:ℝ)/d) (b : Fin r → Bool) (a : Fin d) :
    ∑ j, (√((d:ℝ)/L) * direction (b j) * U a j)^2 ≤ (r:ℝ)/L := by
  simp only [mul_pow,direction_sq,Real.sq_sqrt (show 0 ≤ (d:ℝ)/L by positivity),mul_one]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (lev a) (by positivity : 0 ≤ (d:ℝ)/L)).trans ?_
  rw [div_mul_div_comm, mul_comm (L:ℝ), mul_div_mul_left _ _ (by positivity : (d:ℝ) ≠ 0)]

private def switchSign {g r : ℕ} (i : Fin g) (j : Fin r) :
    Equiv.Perm (Fin g → Fin r → Bool) :=
  let f (b : Fin g → Fin r → Bool) (a l) := if a = i ∧ l = j then !(b a l) else b a l
  have h (b) : f (f b) = b := by
    funext a l
    by_cases eq : a = i ∧ l = j <;> simp [f,eq]
  ⟨f,f,h,h⟩

/-- Each signed column in a group is nonzero, even if all other columns
overlap its support. Hence switching a sign changes the stacked matrix. -/
private theorem switch_ne {d r : ℕ} (U : Mat d r) (gram : U.transpose * U = 1)
    (j : Fin r) (w : ℝ) (hw : 0 < w) (b : Bool) :
    ∃ a, √w * direction b * U a j ≠ √w * direction (!b) * U a j := by
  obtain ⟨a,ha⟩ : ∃ a, U a j ≠ 0 := by
    by_contra! h
    have c := congrFun (congrFun gram j) j
    simp [Matrix.mul_apply, h] at c
  refine ⟨a, ?_⟩
  intro h
  have hz := mul_left_cancel₀ (Real.sqrt_pos.mpr hw).ne' (mul_right_cancel₀ ha h)
  cases b <;> norm_num [direction] at hz


/-- The finite state space admits all assignments of the designated
signs. Flipping a bit means changing exactly its group and column. -/
structure SignedStack (L r : ℕ) extends StackedFrame L r where
  signs : (Fin (L/r) → Fin ((r+1)/2) → Bool) → states
  toggle : ∀ i j ω, signs (fun a l => if a = i ∧ l = j then !(ω a l) else ω a l) =
      flip i j (signs ω)

private def putSigns {g r : ℕ} (ω : Fin g → Fin ((r+1)/2) → Bool)
    (a : Fin g) (l : Fin r) :=
  if h : l.val < (r+1)/2 then ω a ⟨l.val,h⟩ else false

private theorem putSigns_toggle {g r : ℕ} (i : Fin g) (j : Fin ((r+1)/2))
    (ω : Fin g → Fin ((r+1)/2) → Bool) :
    putSigns (r:=r) (fun a l => if a = i ∧ l = j then !(ω a l) else ω a l) =
      switchSign i (locIndex (r:=r) j) (putSigns ω) := by
  funext a l
  by_cases h : l.val < (r+1)/2
  · simp [putSigns, switchSign, h, Fin.ext_iff, locIndex]
  · have hl : l ≠ locIndex (r:=r) j := by
      intro e
      rw [e] at h
      exact h j.isLt
    simp [putSigns, switchSign, h, hl]

/-- Stack independently signed groups of between r and 2r−1 rows.
Each group contributes its fractional weight times the identity to the Gram
matrix. Flipping one designated sign changes at most two rows of one column. -/
theorem signed_stacked_frame {L r : ℕ} (hr : 0 < r) (hrL : r ≤ L)
    (frames : ∀ d : ℕ, r ≤ d → d < 2*r → Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2)) :
    Nonempty (SignedStack L r) := by
  classical
  obtain ⟨d,dim,total⟩ := group_sizes hr hrL
  let g := L/r
  let F (i : Fin g) := Classical.choice (frames (d i) (dim i).1 (dim i).2)
  let e : (Σ i, Fin (d i)) ≃ Fin L := Fintype.equivFinOfCardEq (by
    simpa [Fintype.card_sigma] using total)
  let w (i : Fin g) := (d i:ℝ)/L
  have Lpos := hr.trans_le hrL
  have dp (i : Fin g) := hr.trans_le (dim i).1
  have wp (i : Fin g) : 0 < w i := div_pos (by exact_mod_cast dp i) (by exact_mod_cast Lpos)
  let R (b : Fin g → Fin r → Bool) (x : Σ i, Fin (d i)) (j : Fin r) :=
    √(w x.1) * direction (b x.1 j) * (F x.1).U x.2 j
  let U (b : Fin g → Fin r → Bool) : Mat L r := fun a => R b (e.symm a)
  let blocks (i : Fin g) (j : Fin ((r+1)/2)) :=
    ((F i).blocks j).image (fun a => e ⟨i,a⟩)
  refine ⟨⟨⟨Fin g → Fin r → Bool, inferInstance, inferInstance, U, ?_, ?_, blocks, ?_, ?_,
    fun i j => switchSign i (locIndex (r:=r) j), ?_, ?_⟩,
    putSigns (r:=r), putSigns_toggle (r:=r)⟩⟩
  · intro b
    ext j l
    change (∑ a, R b (e.symm a) j * R b (e.symm a) l) = _
    rw [e.symm.sum_comp (fun x => R b x j * R b x l), Fintype.sum_sigma]
    have group (i : Fin g) :
        ∑ a : Fin (d i), R b ⟨i,a⟩ j * R b ⟨i,a⟩ l = w i * (1 : Mat r r) j l :=
      group_gram (F i).U (F i).gram (w i) (wp i).le (b i) j l
    have weight : ∑ i, w i = 1 := by
      unfold w
      rw [← sum_div, ← Nat.cast_sum, total, div_self (by positivity)]
    simp_rw [group]
    rw [← sum_mul, weight, one_mul]
  · intro b a
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective a
    dsimp only [U]
    rw [e.symm_apply_apply]
    exact group_leverage (dp i) (F i).U (F i).leverage (b i) u
  · intro i k j l h
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,eq⟩ := mem_image.mp hb
    have same := e.injective eq
    have first : k = i := congrArg Sigma.fst same
    subst k
    have uv : v = u := Sigma.mk.inj_iff.mp same |>.2 |> eq_of_heq
    subst v
    exact disjoint_left.mp ((F i).disj j l (fun eq => h (by rw [eq]))) hu hv
  · intro i j
    refine card_image_le.trans ?_
    exact_mod_cast (F i).size j
  · intro i j b eq
    obtain ⟨u,h⟩ := switch_ne (F i).U (F i).gram (locIndex (r:=r) j) (w i) (wp i) (b i (locIndex (r:=r) j))
    apply h
    have same := congrFun (congrFun eq (e ⟨i,u⟩)) (locIndex (r:=r) j)
    dsimp only [U,e.symm_apply_apply] at same
    simpa [R,switchSign] using same
  · intro i j b a l out
    obtain ⟨⟨k,u⟩,rfl⟩ := e.surjective a
    dsimp only [U,e.symm_apply_apply]
    by_cases eq : k = i ∧ l = locIndex (r:=r) j
    · rcases eq with ⟨rfl,rfl⟩
      have no : u ∉ (F k).blocks j :=
        fun hu => out.resolve_right (not_not.mpr rfl) (mem_image.mpr ⟨u,hu,rfl⟩)
      simp [R,(F k).supp j u no]
    · simp [R,switchSign,eq]

/-- Forgetting the parametrization gives the abstract paired family. -/
theorem stacked_frame {L r : ℕ} (hr : 0 < r) (hrL : r ≤ L)
    (frames : ∀ d : ℕ, r ≤ d → d < 2*r → Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2)) :
    Nonempty (StackedFrame L r) := by
  obtain ⟨F⟩ := signed_stacked_frame hr hrL frames
  exact ⟨F.toStackedFrame⟩

end
end MatrixCompletion.Minimax
