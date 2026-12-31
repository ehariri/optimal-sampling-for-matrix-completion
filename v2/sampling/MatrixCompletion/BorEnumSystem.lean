import MatrixCompletion.BorEnumCoord

/-! # Cubic systems for the dual-frame charts -/

namespace MatrixCompletion.Nonadaptive.BorCoord
noncomputable section
open Classical Leverage

variable {n m r : ℕ}

/-- Assemble the pivot equations, duality, symmetry, diagonal and block support.
The latter three tests depend linearly on the projection argument. -/
def side (I : Fin r ↪ Fin n) (a : Fin n → Fin (r+1))
    (X : Mat n r) (G : Mat r r) (P : Mat n n) : SideIx n r → ℝ :=
  Sum.elim (fun e => X (I e.1) e.2) (Sum.elim (fun e => G e.1 e.2)
    (Sum.elim (fun e => P e.2 e.1 - P e.1 e.2) (Sum.elim (fun i => P i i)
      (fun e => if a e.1 ≠ 0 ∧ a e.1 = a e.2 then 0 else P e.1 e.2))))

def target (r : ℕ) (s : Fin n → ℝ) : SideIx n r → ℝ :=
  Sum.elim (fun e => (1 : Mat r r) e.1 e.2) (Sum.elim (fun e => (1 : Mat r r) e.1 e.2)
    (Sum.elim (fun _ => 0) (Sum.elim s (fun _ => 0))))

def value (x : Ix n m r → ℝ) := A x * C x * (U x).transpose

def system (I : Fin r ↪ Fin n) (K : Fin r ↪ Fin m)
    (a : Fin n → Fin (r+1)) (b : Fin m → Fin (r+1)) (Ω : Sample n m)
    (x : Ix n m r → ℝ) : EqIx n m r → ℝ :=
  Sum.elim (side I a (A x) ((B x).transpose * A x) (A x * (B x).transpose))
    (Sum.elim (side K b (U x) ((V x).transpose * U x) (U x * (V x).transpose))
      (fun e => sampleProj Ω (value x) e.1 e.2))

def data (r : ℕ) (s : Scores n m) (Y : Mat n m) : EqIx n m r → ℝ :=
  Sum.elim (target r s.1) (Sum.elim (target r s.2) (fun e => Y e.1 e.2))

section
variable {ι : Type}

private def Degree (k : ℕ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧ ∀ x, f x = MvPolynomial.eval x p

private theorem coord (j : ι) : Degree 1 (fun x => x j) :=
  ⟨MvPolynomial.X j, by simp, by simp⟩

private theorem Degree.zero (d : ℕ) : Degree (ι:=ι) d (fun _ => 0) :=
  ⟨0,by simp,by simp⟩

private theorem Degree.raise {d k : ℕ} {f : (ι → ℝ) → ℝ} (h : Degree d f)
    (le : d ≤ k) : Degree k f := by
  obtain ⟨p,hp,eq⟩ := h
  exact ⟨p,hp.trans le,eq⟩

private theorem Degree.sub {d : ℕ} {f g : (ι → ℝ) → ℝ} (hf : Degree d f)
    (hg : Degree d g) : Degree d (fun x => f x - g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p-q,(MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq),
    fun x => by simp only [map_sub,ep,eq]⟩

private theorem Degree.product {k d t : ℕ} {X : (ι → ℝ) → Mat n t} {Y : (ι → ℝ) → Mat t m}
    (hx : ∀ i j, Degree k (fun x => X x i j))
    (hy : ∀ i j, Degree d (fun x => Y x i j)) (i : Fin n) (j : Fin m) :
    Degree (k+d) (fun x => (X x * Y x) i j) := by
  choose p hp ep using hx
  choose q hq eq using hy
  refine ⟨∑ l, p i l * q l j, (MvPolynomial.totalDegree_finset_sum _ _).trans ?_, ?_⟩
  · exact Finset.sup_le fun l _ => (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (hp i l) (hq l j))
  · intro x
    simp only [Matrix.mul_apply,map_sum,map_mul,ep,eq]

private theorem side_degree (I : Fin r ↪ Fin n) (a : Fin n → Fin (r+1))
    (P Q : (ι → ℝ) → Mat n r)
    (hp : ∀ i j, Degree 1 (fun x => P x i j)) (hq : ∀ i j, Degree 1 (fun x => Q x i j))
    (e : SideIx n r) :
    Degree 3 (fun x => side I a (P x) ((Q x).transpose * P x) (P x * (Q x).transpose) e) := by
  have tr : ∀ i j, Degree 1 (fun x => (Q x).transpose i j) := fun i j => hq j i
  have gr := Degree.product (X := fun x => (Q x).transpose) (Y:=P) tr hp
  have pr := Degree.product (X:=P) (Y := fun x => (Q x).transpose) hp tr
  rcases e with e | e | e | e | e
  · exact (hp (I e.1) e.2).raise (by decide)
  · exact (gr e.1 e.2).raise (by decide)
  · exact ((pr e.2 e.1).sub (pr e.1 e.2)).raise (by decide)
  · exact (pr e e).raise (by decide)
  · by_cases active : a e.1 ≠ 0 ∧ a e.1 = a e.2
    · simpa only [side,Sum.elim_inr,if_pos active] using Degree.zero (ι:=ι) 3
    · simpa only [side,Sum.elim_inr,if_neg active] using (pr e.1 e.2).raise (by decide : 2 ≤ 3)
end

private theorem system_degree (I : Fin r ↪ Fin n) (K : Fin r ↪ Fin m)
    (a : Fin n → Fin (r+1)) (b : Fin m → Fin (r+1)) (Ω : Sample n m)
    (e : EqIx n m r) : Degree 3 (fun x => system I K a b Ω x e) := by
  have pa : ∀ i j, Degree 1 (fun x : Ix n m r → ℝ => A x i j) :=
    fun i j => coord (ι:=Ix n m r) (.inl (i,j))
  have pu : ∀ i j, Degree 1 (fun x : Ix n m r → ℝ => U x i j) :=
    fun i j => coord (ι:=Ix n m r) (.inr (.inr (.inl (i,j))))
  rcases e with e | e | e
  · exact side_degree I a A B pa (fun i j => coord (ι:=Ix n m r) (.inr (.inl (i,j)))) e
  · exact side_degree K b U V pu (fun i j => coord (ι:=Ix n m r) (.inr (.inr (.inr (.inl (i,j)))))) e
  · have pc : ∀ i j, Degree 1 (fun x : Ix n m r → ℝ => C x i j) :=
      fun i j => coord (ι:=Ix n m r) (.inr (.inr (.inr (.inr (i,j)))))
    have ac := Degree.product (X:=A) (Y:=C) pa pc
    have prod := Degree.product (X:=fun x => A x * C x)
      (Y:=fun x => (U x).transpose) ac (fun i j => pu j i) e.1 e.2
    by_cases he : e ∈ Ω
    · simpa only [system, Sum.elim_inr,sampleProj,Prod.mk.eta,if_pos he,value] using prod
    · simpa only [system, Sum.elim_inr,sampleProj,Prod.mk.eta,if_neg he] using
        Degree.zero (ι:=Ix n m r) 3

/-- The mask enters only the last block of equations. -/
def chart (I : Fin r ↪ Fin n) (K : Fin r ↪ Fin m)
    (a : Fin n → Fin (r+1)) (b : Fin m → Fin (r+1))
    (z : Scores n m) (Ω : Sample n m) : BorPolynomialChart n m (Ix n m r) (EqIx n m r) where
  value := value
  value_cont := by
    have ha : Continuous (A (n:=n) (m:=m) (r:=r)) :=
      continuous_matrix fun i j => continuous_apply (ι:=Ix n m r) (A:=fun _ => ℝ) (.inl (i,j))
    have hc : Continuous (C (n:=n) (m:=m) (r:=r)) :=
      continuous_matrix fun i j => continuous_apply (ι:=Ix n m r) (A:=fun _ => ℝ) (.inr (.inr (.inr (.inr (i,j)))))
    have hu : Continuous (U (n:=n) (m:=m) (r:=r)) :=
      continuous_matrix fun i j => continuous_apply (ι:=Ix n m r) (A:=fun _ => ℝ) (.inr (.inr (.inl (i,j))))
    exact (ha.matrix_mul hc).matrix_mul hu.matrix_transpose
  system := system I K a b Ω
  cubic := by
    intro e
    obtain ⟨p,deg,eq⟩ := system_degree I K a b Ω e
    exact ⟨p,Nat.lt_succ_of_le deg,eq⟩
  data := data r z
  data_cont := by
    apply continuous_pi
    rintro (e | e | e)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id.matrix_elem e.1 e.2

variable {I : Fin r ↪ Fin n} {K : Fin r ↪ Fin m}
  {a : Fin n → Fin (r+1)} {b : Fin m → Fin (r+1)}
  {s : Fin n → ℝ} {t : Fin m → ℝ}
  {P Q : Mat n r} {R S : Mat m r} {T : Mat r r}

theorem SideOK.satisfies (ok : SideOK I a s P Q) :
    side I a P (Q.transpose * P) (P * Q.transpose) = target r s := by
  funext e
  rcases e with e | e | e | e | e
  · exact congrFun (congrFun ok.pivot e.1) e.2
  · exact congrFun (congrFun ok.gram e.1) e.2
  · exact sub_eq_zero.mpr (congrFun (congrFun ok.symm e.1) e.2)
  · exact ok.diag e
  · simp only [side,target,Sum.elim_inr]
    split
    · rfl
    · next h => exact by_contra fun ne => h (ok.block _ _ ne)

theorem chart_solution (Ω : Sample n m) (left : SideOK I a s P Q)
    (right : SideOK K b t R S) :
    (chart I K a b (s,t) Ω).system (pack P Q R S T) =
      (chart I K a b (s,t) Ω).data (sampleProj Ω (P*T*R.transpose)) := by
  change system I K a b Ω _ = data r (s,t) _
  simp only [system,A_pack,B_pack,U_pack,V_pack,left.satisfies,right.satisfies]
  rfl

end
end MatrixCompletion.Nonadaptive.BorCoord
