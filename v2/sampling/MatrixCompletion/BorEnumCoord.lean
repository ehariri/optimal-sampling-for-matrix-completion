import MatrixCompletion.BorEnumChart

/-! # Coordinates for two pairs of dual frames and a core -/

namespace MatrixCompletion.Nonadaptive.BorCoord
noncomputable section
open Classical

abbrev Ix (n m r : ℕ) :=
  Entry n r ⊕ Entry n r ⊕ Entry m r ⊕ Entry m r ⊕ Entry r r
abbrev SideIx (n r : ℕ) := Entry r r ⊕ Entry r r ⊕ Entry n n ⊕ Fin n ⊕ Entry n n
abbrev EqIx (n m r : ℕ) := SideIx n r ⊕ SideIx m r ⊕ Entry n m
abbrev Index (n m r : ℕ) :=
  (Fin r ↪ Fin n) × (Fin r ↪ Fin m) × (Fin n → Fin (r+1)) × (Fin m → Fin (r+1))

variable {n m r : ℕ}

def A (z : Ix n m r → ℝ) : Mat n r := fun i j => z (.inl (i,j))
def B (z : Ix n m r → ℝ) : Mat n r := fun i j => z (.inr (.inl (i,j)))
def U (z : Ix n m r → ℝ) : Mat m r := fun i j => z (.inr (.inr (.inl (i,j))))
def V (z : Ix n m r → ℝ) : Mat m r := fun i j => z (.inr (.inr (.inr (.inl (i,j)))))
def C (z : Ix n m r → ℝ) : Mat r r := fun i j => z (.inr (.inr (.inr (.inr (i,j)))))

def pack (P Q : Mat n r) (R S : Mat m r) (T : Mat r r) : Ix n m r → ℝ :=
  Sum.elim (fun e => P e.1 e.2) (Sum.elim (fun e => Q e.1 e.2)
    (Sum.elim (fun e => R e.1 e.2) (Sum.elim (fun e => S e.1 e.2) (fun e => T e.1 e.2))))

section
variable (P Q : Mat n r) (R S : Mat m r) (T : Mat r r)
@[simp] theorem A_pack : A (pack P Q R S T) = P := rfl
@[simp] theorem B_pack : B (pack P Q R S T) = Q := rfl
@[simp] theorem U_pack : U (pack P Q R S T) = R := rfl
@[simp] theorem V_pack : V (pack P Q R S T) = S := rfl
@[simp] theorem C_pack : C (pack P Q R S T) = T := rfl
end

@[simp] theorem pack_unpack (z : Ix n m r → ℝ) :
    pack (A z) (B z) (U z) (V z) (C z) = z := by
  funext i
  rcases i with _ | _ | _ | _ | _ <;> rfl

theorem unpack_inj {z t : Ix n m r → ℝ} (ha : A z = A t) (hb : B z = B t)
    (hu : U z = U t) (hv : V z = V t) (hc : C z = C t) : z = t := by
  calc
    z = _ := (pack_unpack z).symm
    _ = t := by rw [ha,hb,hu,hv,hc,pack_unpack]

theorem unpack_zero {z : Ix n m r → ℝ} (ha : A z = 0) (hb : B z = 0)
    (hu : U z = 0) (hv : V z = 0) (hc : C z = 0) : z = 0 :=
  unpack_inj ha hb hu hv hc

theorem card_ix (hrm : r ≤ m) (hmn : m ≤ n) :
    Fintype.card (Ix n m r) ≤ 5*r*n := by
  simp only [Ix,Entry,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  nlinarith only [Nat.mul_le_mul_right r hmn,Nat.mul_le_mul_right r (hrm.trans hmn)]

private theorem card_embed (r n : ℕ) :
    Fintype.card (Fin r ↪ Fin n) ≤ (r+1)^n := by
  let code (I : Fin r ↪ Fin n) (i : Fin n) : Option (Fin r) :=
    if h : ∃ j, I j = i then some h.choose else none
  have key (I : Fin r ↪ Fin n) (j : Fin r) : code I (I j) = some j := by
    have h : ∃ k, I k = I j := ⟨j,rfl⟩
    exact (dif_pos h).trans (congrArg some (I.injective h.choose_spec))
  have inj : Function.Injective code := by
    intro I J he
    apply Function.Embedding.ext
    intro j
    have eq := key I j
    rw [he] at eq
    unfold code at eq
    split at eq
    · next h =>
      have id := Option.some.inj eq
      exact h.choose_spec.symm.trans (congrArg J id)
    · contradiction
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

theorem card_index (n m r : ℕ) :
    Fintype.card (Index n m r) ≤ (r+1)^(2*(n+m)) := by
  simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [two_mul, pow_add, pow_add]
  refine (Nat.mul_le_mul (card_embed r n) (Nat.mul_le_mul (card_embed r m) le_rfl)).trans ?_
  exact le_of_eq (by ring)

/-- Frame equations at the selected pivots and component labels. -/
structure SideOK (I : Fin r ↪ Fin n) (a : Fin n → Fin (r+1)) (s : Fin n → ℝ)
    (A B : Mat n r) : Prop where
  pivot : A.submatrix I id = 1
  gram : B.transpose * A = 1
  symm : (A * B.transpose).transpose = A * B.transpose
  diag : ∀ i, (A * B.transpose) i i = s i
  block : ∀ i j, (A * B.transpose) i j ≠ 0 → a i ≠ 0 ∧ a i = a j

/-- Homogeneous linearization of the same equations. -/
structure SideKer (I : Fin r ↪ Fin n) (a : Fin n → Fin (r+1))
    (A B H J : Mat n r) : Prop where
  pivot : H.submatrix I id = 0
  gram : J.transpose * A + B.transpose * H = 0
  symm : (H * B.transpose + A * J.transpose).transpose = H * B.transpose + A * J.transpose
  diag : ∀ i, (H * B.transpose + A * J.transpose) i i = 0
  block : ∀ i j, (H * B.transpose + A * J.transpose) i j ≠ 0 → a i ≠ 0 ∧ a i = a j

end
end MatrixCompletion.Nonadaptive.BorCoord
