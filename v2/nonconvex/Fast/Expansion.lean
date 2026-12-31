import Fast.ExpansionFrame

/-!
# Matrix-valued trace expansions

The word is independent of the mask. The closed product for a frame
is first written on the ambient side with a terminal Gram slot and then
transported to the thin side by cyclicity. A sampled diagonal consists
of identity plus a centered diagonal from the anchor. In a dilation,
the multiplier is zero on the anchor's own side, so this positive
diagonal includes identity on that side as well.
-/
noncomputable section
namespace Fast.Expansion
open TraceGraph Finset
open scoped Classical Matrix InnerProductSpace

variable {X 𝕜 E J : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype X] [Fintype J]

def thin (A : Matrix X J 𝕜) (ξ : Mask X) (o : X) (a : Center) : Matrix J J 𝕜 :=
  Aᴴ * Matrix.diagonal (centerWeight ξ o a) * A

omit [Fintype J] in
theorem thin_eq (A : Matrix X X 𝕜) (W : Matrix X J 𝕜) (ξ : Mask X) (o : X)
    (a : Center) :
    thin (A * W) ξ o a = Wᴴ * middle A ξ o a * W := by
  simp [thin,middle,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem trace_thin (A : Matrix X X 𝕜) (W : Matrix X J 𝕜) (ξ : Mask X) (o : X)
    {cs : List Center} (hne : cs ≠ []) :
    Matrix.trace ((cs.map (thin (A * W) ξ o)).prod) =
    Matrix.trace (blocks A (W * Wᴴ) ξ o cs) := by
  have aux : ∀ ls : List Center, ls ≠ [] →
      (ls.map (thin (A * W) ξ o)).prod = Wᴴ * pieces A (W * Wᴴ) ξ o ls * W := by
    intro ls hh
    induction ls with
    | nil => contradiction
    | cons a tail ih =>
      cases tail with
      | nil => simp [pieces,thin_eq]
      | cons b tail =>
        rw [List.map_cons,List.prod_cons,thin_eq,ih (by simp),pieces]
        simp only [Matrix.mul_assoc]
  rw [aux cs hne,← pieces_blocks _ _ _ _ hne,Matrix.mul_assoc Wᴴ,Matrix.trace_mul_comm Wᴴ,
    Matrix.mul_assoc]

def rows (u : X → EuclideanSpace 𝕜 J) : Matrix X J 𝕜 :=
  Matrix.of fun x j => star (u x j)

omit [Fintype X] in
theorem rows_gram (u : X → EuclideanSpace 𝕜 J) :
    rows u * (rows u)ᴴ = gramBlock u := by
  ext i j
  change (rows u * (rows u)ᴴ) i j = ⟪u i,u j⟫_𝕜
  rw [Matrix.mul_apply,PiLp.inner_apply]
  exact sum_congr rfl fun l _ => by simp [rows,RCLike.inner_apply,mul_comm]

def marks {k : ℕ} (a : Fin k → Bool) : List Center :=
  List.ofFn fun i => if a i then .mark else .plain

@[simp] theorem marks_length {k : ℕ} (a : Fin k → Bool) : (marks a).length = k := by
  simp [marks]

@[simp] theorem marks_no_pin {k : ℕ} (a : Fin k → Bool) : (marks a).count .pin = 0 := by
  apply List.count_eq_zero_of_not_mem
  simp [marks,List.mem_ofFn]
  intro i
  split <;> decide

theorem all_choices (T : Center → Matrix J J 𝕜) (k : ℕ) :
    (T .plain + T .mark)^k =
      ∑ a : Fin k → Bool, ((marks a).map T).prod := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool, add_mul, Matrix.mul_sum, Matrix.mul_sum,add_comm]
    simp [marks,List.ofFn_succ,Fin.consEquiv_apply]

theorem sampled_matrix (A : Matrix X J 𝕜) (ξ : Mask X) (o : X) (k : ℕ) :
    Matrix.trace ((Aᴴ * Matrix.diagonal (fun i => (1 : 𝕜) + scale ξ o i) * A)^k) =
      ∑ a : Fin k → Bool, Matrix.trace (((marks a).map (thin A ξ o)).prod) := by
  have h : Aᴴ * Matrix.diagonal (fun i => (1 : 𝕜) + scale ξ o i) * A =
      thin A ξ o .plain + thin A ξ o .mark := by
    unfold thin
    rw [← Matrix.add_mul,← Matrix.mul_add, Matrix.diagonal_add]
    rfl
  rw [h,all_choices,Matrix.trace_sum]

variable [FiniteDimensional 𝕜 E]

theorem thin_expansion (u : X → E) (ts : List (Node 𝕜 E)) (W : Matrix X J 𝕜)
    (hW : W * Wᴴ = gramBlock u) {cs : List Center} (hne : cs ≠ []) :
    let G := frameTrace (ts.map Node.shape) cs
    ∃ w : Word 𝕜 E X G, w.length = G.n + cs.count .pin ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      Matrix.trace ((cs.map (thin (rowMatrix u ts ξ * W) ξ o)).prod) =
        WordSum (frameTrace_spec (ts.map Node.shape) cs).1 u w ξ o := by
  obtain ⟨w,hw,hc,h⟩ := frame_expansion u ts hne
  refine ⟨w,hw,hc,?_⟩
  intro ξ o
  rw [trace_thin _ _ _ _ hne,hW,h]

theorem frame_power (u : X → E) (ts : List (Node 𝕜 E)) (W : Matrix X J 𝕜)
    (hW : W * Wᴴ = gramBlock u) {k : ℕ} (hk : 0 < k) (a : Center) :
    let cs := List.replicate k a
    let G := frameTrace (ts.map Node.shape) cs
    ∃ w : Word 𝕜 E X G, w.length = G.n + cs.count .pin ∧
      (∀ z, z ≠ 0 → z ∈ Cycle.support w) ∧
      ∀ ξ : Mask X, ∀ o : X,
      Matrix.trace ((thin (rowMatrix u ts ξ * W) ξ o a)^k) =
        WordSum (frameTrace_spec (ts.map Node.shape) cs).1 u w ξ o := by
  obtain ⟨w,hw,hc,h⟩ := thin_expansion u ts W hW
    (cs := List.replicate k a) (by simp [hk.ne'])
  exact ⟨w,hw,hc,fun ξ o => by simpa using h ξ o⟩

theorem sampled_expansion (u : X → E) (ts : List (Node 𝕜 E)) (W : Matrix X J 𝕜)
    (hW : W * Wᴴ = gramBlock u) {k : ℕ} (hk : 0 < k) :
    let G := fun a : Fin k → Bool => frameTrace (ts.map Node.shape) (marks a)
    ∃ w : (a : Fin k → Bool) → Word 𝕜 E X (G a),
      (∀ a, (w a).length = (G a).n) ∧
      (∀ a z, z ≠ 0 → z ∈ Cycle.support (w a)) ∧
      ∀ ξ : Mask X, ∀ o : X,
      let A := rowMatrix u ts ξ * W
      Matrix.trace ((Aᴴ * Matrix.diagonal (fun i => (1 : 𝕜) + scale ξ o i) * A)^k) =
        ∑ a : Fin k → Bool,
          WordSum (frameTrace_spec (ts.map Node.shape) (marks a)).1 u (w a) ξ o := by
  have hn (a : Fin k → Bool) : marks a ≠ [] := by
    intro h
    have he := marks_length a
    rw [h,List.length_nil] at he
    omega
  choose w hw hc h using fun a => thin_expansion u ts W hW (hn a)
  refine ⟨w,?_,hc,?_⟩
  · intro a
    simpa using hw a
  · intro ξ o
    dsimp only
    rw [sampled_matrix]
    exact sum_congr rfl fun a _ => h a ξ o

end Fast.Expansion

