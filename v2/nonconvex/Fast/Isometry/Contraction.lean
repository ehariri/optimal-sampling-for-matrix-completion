import Fast.Isometry.Cumulants

/-!
This module adapts the finite matrix-completion proof accompanying E. Hariri,
*Optimal Matrix Completion* (arXiv:2611.40571). The dependency subset for
tangent isometry is kept here so the project builds independently.

Original modules: TerminalRegisterTensor, CycleFrame, DirectMomentRegroup, DirectEndpoint, TerminalSingleRepeatTraceScale.
-/

/-! # Squared operator bounds for a finite matrix and its transpose -/
namespace MatrixCompletion.Online.Register
open Matrix
open scoped BigOperators Classical
noncomputable section

/-- A squared operator bound on a finite coefficient array, independently
of the enumeration of its row and column indices. -/
def EnergyBound {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ) (h : ℝ) : Prop :=
  ∀ x : J → ℝ,(∑ i,(∑ j,A i j*x j)^2)≤h*∑ j,(x j)^2

variable {I J : Type*} [Fintype I] [Fintype J]

theorem EnergyBound.transpose {C : I → J → ℝ} {a : ℝ} (ha : 0≤a) (h : EnergyBound C a) :
    EnergyBound (fun j i => C i j) a := by
  intro y
  let x (j:J) := ∑i,C i j*y i
  let U := ∑j,(x j)^2
  let V := ∑i,(y i)^2
  have un : 0≤U := Finset.sum_nonneg fun j _ => sq_nonneg _
  have vn : 0≤V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have eq : U=∑i,y i*(∑j,C i j*x j) := by
    dsimp only [U]; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    change (x j)^2=∑ i,y i*(C i j*x j)
    rw [show (x j)^2=x j*x j by ring]
    conv_lhs => lhs; unfold x
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun i => ∑j,C i j*x j)
  rw [←eq] at cs
  change U^2≤V* _ at cs
  have cap := cs.trans (mul_le_mul_of_nonneg_left (h x) vn)
  change U≤a*V
  exact le_of_not_gt (fun bad => by have pos : 0<U := (mul_nonneg ha vn).trans_lt bad; nlinarith only [cap,mul_lt_mul_of_pos_right bad pos])

end
end MatrixCompletion.Online.Register

/-! Each label has a fixed register: `none` is the vacuum and `some a` records the physical index.
Reading a word gives a row, diagonal, or column of rank-one operators on that register.
This is the matrix-unit construction of Albar, Junge and Zhao, §2, specialized to frames. -/
namespace MatrixCompletion.Online.Register.DirectMoment.DirectEven
open Matrix
open private frame_pair from Fast.Isometry.Basis
open scoped BigOperators Classical
noncomputable section

private def mark (active : Prop) [Decidable active] {α : Type*} (i : α) : Option α :=
  if active then some i else none

private def leg {n r : ℕ} (U : Mat n r) (active : Prop) [Decidable active] (a : Fin n)
    (x : Option (Fin n) × Fin r) : ℝ := if mark active a = x.1 then U a x.2 else 0

private theorem leg_apply {n r : ℕ} (U : Mat n r) (b : Prop) [Decidable b]
    (v : Option (Fin n) × Fin r → ℝ) (a : Fin n) :
    (∑ x,leg U b a x * v x) = ∑ k,U a k * v (mark b a,k) := by
  simp [leg,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq]

private theorem leg_energy {n r : ℕ} (U : Mat n r) (bessel : EnergyBound U 1)
    {L : ℝ} (lp : 0≤L) (lev : ∀ i,frameLeverage U i≤L) (b : Prop) [Decidable b] :
    EnergyBound (leg U b) (L^(if b then 1 else 0)) := by
  intro f
  simp_rw [leg_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : b
  · simp only [if_pos h,mark,pow_one]
    have cs (a : Fin n) := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U a) (fun k => f (some a,k))).trans
      (mul_le_mul_of_nonneg_right (lev a) (Finset.sum_nonneg fun k _ => sq_nonneg _))
    rw [Fintype.sum_option]
    exact (Finset.sum_le_sum fun a _ => cs a).trans (by
      rw [←Finset.mul_sum]; gcongr; apply le_add_of_nonneg_left; positivity)
  · simpa only [mark,if_neg h,pow_zero,one_mul] using
      (bessel (fun k => f (none,k))).trans (by
        simp only [one_mul,Fintype.sum_option]; apply le_add_of_nonneg_right; positivity)

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {w : Q → ℕ} {r : ℕ}
private abbrev Registers {Q : Type*} (w : Q → ℕ) := (j : Q) → Option (Fin (w j))
local notation "A" => Registers w
local notation "H" => (A → Fin r → ℝ)

private def energy (f : H) := ∑ z,∑ k,(f z k)^2

/-- Row, diagonal or column matrix units according to the two visits at the cut. -/
private def advance (j : Q) (U : Mat (w j) r) (old later : Prop) [Decidable old] [Decidable later]
    (f : H) (z : A) (k : Fin r) : ℝ :=
  ∑ a, (if mark later a = z j then U a k else 0) *
    (∑ l,U a l * f (Function.update z j (mark old a)) l)

/-- The two legs of a visit cost one leverage factor each in squared energy exactly when
the corresponding end of the register is occupied. All other registers are spectators. -/
theorem fixedVisit_energy (j : Q) (U : Mat (w j) r) (bessel : EnergyBound U 1)
    {L : ℝ} (lp : 0≤L) (lev : ∀ i,frameLeverage U i≤L)
    (old later : Prop) [Decidable old] [Decidable later] (f : H) :
    energy (advance j U old later f) ≤ L^((if old then 1 else 0)+(if later then 1 else 0))*energy f := by
  let e := Equiv.piSplitAt j (fun a => Option (Fin (w a)))
  unfold energy
  rw [←e.symm.sum_comp,←e.symm.sum_comp (fun z => ∑ k,(f z k)^2)]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_comm (f:=fun a b => ∑ k,(f (e.symm (a,b)) k)^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  let v (x : Option (Fin (w j)) × Fin r) := f (e.symm (x.1,b)) x.2
  let g (a : Fin (w j)) := ∑ l,U a l * v (mark old a,l)
  have h₁ := leg_energy U bessel lp lev old v
  simp_rw [leg_apply] at h₁
  have h₂ := (EnergyBound.transpose (pow_nonneg lp _) (leg_energy U bessel lp lev later)) g
  rw [Fintype.sum_prod_type] at h₁ h₂
  have tag (a : Option (Fin (w j))) : (e.symm (a,b)) j = a := by simp [e]
  have upd (a c : Option (Fin (w j))) : Function.update (e.symm (a,b)) j c = e.symm (c,b) := by
    funext k; by_cases h : k=j <;> simp [e,Equiv.piSplitAt,Function.update,h]
  simp only [advance,tag,upd]
  change _ ≤ L^_ * _
  rw [pow_add,mul_comm (L^_),mul_assoc]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (pow_nonneg lp _))

private abbrev Assign (w : Q → ℕ) (S : Finset Q) := (j : S) → Fin (w j)
local notation "V" => Assign w

private def coord {S : Finset Q} (y : V S) (j : Q) : Option (Fin (w j)) :=
  if hj : j∈S then some (y ⟨j,hj⟩) else none

private def boundary {S : Finset Q} (R : Finset Q) (y : V S) : A :=
  fun j => if j∈R then coord y j else none

private def drop {j : Q} {S : Finset Q} (y : V (insert j S)) : V S :=
  fun k => y ⟨k,Finset.mem_insert_of_mem k.property⟩

omit [Fintype Q] in
/-- Isolate the head coordinate, summing it when the suffix no longer fixes it. -/
private theorem sum_head (j : Q) (S : Finset Q) (G : V S → Fin (w j) → ℝ) :
    (∑ y : V (insert j S), G (drop y) (y ⟨j,Finset.mem_insert_self ..⟩)) =
    ∑ z : V S,∑ a, if mark (j∈S) a = coord z j then G z a else 0 := by
  by_cases h : j∈S
  · have eq := Finset.insert_eq_of_mem h
    simp only [mark,if_pos h,coord,dif_pos h,Option.some.injEq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    let bij : V (insert j S) ≃ V S := {
      toFun := drop
      invFun := fun z i => z ⟨i, by simpa only [eq] using i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact bij.sum_comp (fun z => G z (z ⟨j,h⟩))
  · simp only [mark,if_neg h,coord,dif_neg h,if_true]
    let curry (T : Finset Q) : V T ≃ (∀ i∈T,Fin (w i)) :=
      ⟨fun y i hi => y ⟨i,hi⟩,fun y i => y i i.property,fun _ => rfl,fun _ => rfl⟩
    let e := (curry (insert j S)).trans ((Finset.insertPiProdEquiv (fun i => Fin (w i)) h).trans
      ((Equiv.prodComm ..).trans ((curry S).symm.prodCongr (Equiv.refl _))))
    rw [←Fintype.sum_prod_type (fun z : V S × Fin (w j) => G z.1 z.2)]
    exact e.sum_comp (fun z => G z.1 z.2)

omit [Fintype Q] in
private theorem boundary_head {S R : Finset Q} (j : Q) (y : V (insert j S)) :
    Function.update (boundary (insert j R) (drop y)) j (mark (j∈R) (y ⟨j,Finset.mem_insert_self ..⟩)) =
      boundary R y := by
  funext k
  by_cases h : k=j
  · subst k; simp [boundary,mark,coord]
  · by_cases hs : k∈S <;> simp [boundary,coord,drop,h,hs]

private def labels : List Q → Finset Q
  | [] => ∅
  | j::xs => insert j (labels xs)

private def value (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ) :
    (xs : List Q) → V (labels xs) → Fin r → ℝ
  | [], _ => v
  | j::xs, y =>
    let a := y ⟨j,Finset.mem_insert_self ..⟩
    fun k => U j a k * (U j a ⬝ᵥ value U v xs (drop (j:=j) y))

/-- Pair the propagated vector with the remaining rank-one word, summing the suffix assignments. -/
private def amplitude (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (R : Finset Q) (xs : List Q) (f : H) :=
  ∑ y : V (labels xs), f (boundary R y) ⬝ᵥ value U v xs y

omit [Fintype Q] in
private theorem amplitude_cons (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (j : Q) (xs : List Q) (R : Finset Q) (f : H) :
    amplitude U v R (j::xs) f = amplitude U v (insert j R) xs (advance j (U j) (j∈R) (j∈(labels xs)) f) := by
  let S := (labels xs)
  let G (z : V S) (a : Fin (w j)) :=
    (U j a ⬝ᵥ f (Function.update (boundary (insert j R) z) j (mark (j∈R) a))) * (U j a ⬝ᵥ value U v xs z)
  trans ∑ y : V (insert j S), G (drop y) (y ⟨j,Finset.mem_insert_self ..⟩)
  · unfold amplitude
    apply Finset.sum_congr rfl; intro y _
    simp only [G,boundary_head,value,dotProduct,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sum_head]
  unfold amplitude
  apply Finset.sum_congr rfl; intro y _
  have addr : boundary (insert j R) y j = coord y j := if_pos (Finset.mem_insert_self ..)
  unfold advance dotProduct
  simp only [Finset.sum_mul,addr,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [S]
  by_cases h : mark (j∈labels xs) a = coord y j
  · simp only [h,if_true,G,dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · simp only [h,if_false,Finset.sum_const_zero]
private def cost (R : Finset Q) : List Q → ℕ
  | [] => 0
  | j::xs => ((if j∈R then 1 else 0)+(if j∈labels xs then 1 else 0)) + cost (insert j R) xs

omit [Fintype Q] in
private theorem cost_count (R : Finset Q) (xs : List Q) :
    cost R xs + ((labels xs) \ R).card + (labels xs).card = 2*xs.length := by
  induction xs generalizing R with
  | nil => simp [cost,labels]
  | cons j xs ih =>
    let S := labels xs
    have eq : insert j S \ R = if j∈R then S \ insert j R else insert j (S \ insert j R) := by
      ext a; by_cases h : a=j <;> split_ifs <;> simp_all [Finset.mem_sdiff]
    have prev := ih (insert j R)
    change _ + (S \ insert j R).card + S.card = _ at prev
    change ((if j∈R then 1 else 0)+(if j∈S then 1 else 0) + _) + (insert j S \ R).card + (insert j S).card = _
    rw [eq]
    by_cases hr : j∈R <;> by_cases hs : j∈S <;> simp [hr,hs] at * <;> omega

private def basis (i : Fin r) (k : Fin r) : ℝ := if k=i then 1 else 0

private theorem amplitude_sq (U : (j : Q) → Mat (w j) r)
    (bessel : ∀ j,EnergyBound (U j) 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j a,frameLeverage (U j) a≤L) (i : Fin r) (xs : List Q) (R : Finset Q) (f : H) :
    (amplitude U (basis i) R xs f)^2 ≤ L^(cost R xs)*energy f := by
  induction xs generalizing f R with
  | nil =>
    have empty (y : V ∅) : boundary R y = fun _ => none := by funext k; simp [boundary,coord]
    simp only [amplitude,labels,cost,value,Fintype.sum_unique,empty,basis,dotProduct,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,pow_zero,one_mul]
    exact (Finset.single_le_sum (fun k _ => sq_nonneg (f (fun _ => none) k)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun k _ => sq_nonneg (f z k)) (Finset.mem_univ _))
  | cons j xs ih =>
    rw [amplitude_cons,cost,pow_add,mul_comm (L^_),mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left
      (fixedVisit_energy j (U j) (bessel j) lp (lev j) _ _ f) (pow_nonneg lp _))

omit [Fintype Q] in
private theorem value_prod (U : (j : Q) → Mat (w j) r) (v : Fin r → ℝ)
    (y : (j : Q) → Fin (w j)) (xs : List Q) :
    value U v xs (fun a => y a.val) = (xs.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod *ᵥ v := by
  induction xs with
  | nil => simp [value]
  | cons j xs ih =>
    simp only [value,List.map_cons,List.prod_cons,←Matrix.mulVec_mulVec,Matrix.vecMulVec_mulVec,←ih]
    rfl

/-- Each repeat costs one leverage factor. Labels can use Bessel frames of different widths. -/
theorem cycleFrame_bessel_trace_bound (width : Q → ℕ) (U : (j : Q) → Mat (width j) r)
    (bessel : ∀ j,EnergyBound (U j) 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j i,frameLeverage (U j) i≤L) (w : List Q) (cover : ∀ j,j∈w) :
    |∑ y : (j : Q) → Fin (width j), ((w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod).trace| ≤
      r * L^(w.length-Fintype.card Q) := by
  have ls (ys : List Q) : labels ys = ys.toFinset := by induction ys <;> simp_all [labels]
  have full : labels w = Finset.univ := by rw [ls]; exact Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (cover j)
  let e : ((j : Q) → Fin (width j)) ≃ Assign width (labels w) :=
    ⟨fun y j => y j.val,fun z j => z ⟨j,full ▸ Finset.mem_univ j⟩,fun _ => rfl,fun _ => rfl⟩
  have count := cost_count (∅ : Finset Q) w
  rw [full,Finset.sdiff_empty,Finset.card_univ] at count
  have ex : cost ∅ w = 2*(w.length-Fintype.card Q) := by omega
  let M (y : (j : Q) → Fin (width j)) := (w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod
  have diag (i : Fin r) : |∑ y,M y i i| ≤ L^(w.length-Fintype.card Q) := by
    let f (z : Registers width) (k : Fin r) := if z=(fun _ => none) then basis i k else 0
    have bound := amplitude_sq U bessel lp lev i w ∅ f
    have amp : amplitude U (basis i) ∅ w f = ∑ y,M y i i := by
      unfold amplitude; rw [←e.sum_comp]
      apply Finset.sum_congr rfl; intro y _
      have addr : boundary ∅ (e y) = fun _ => none := by funext k; simp [boundary]
      rw [addr]
      simp only [f,if_true]; rw [show e y = fun j : (labels w : Finset Q) => y j.val from rfl,value_prod]
      simp [M,Matrix.mulVec,dotProduct,basis,ite_mul,mul_ite]
    rw [amp,ex,Nat.mul_comm 2,pow_mul,show energy f = 1 by simp [energy,f,basis,ite_pow,zero_pow],mul_one] at bound
    apply (sq_le_sq₀ (abs_nonneg _) (pow_nonneg lp _)).mp
    simpa using bound
  change |∑ y,(M y).trace| ≤ _
  simp only [Matrix.trace,Matrix.diag_apply]; rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => diag i).trans_eq (by simp))


/-- Orthonormal columns give the contractive frames used by the rectangular coefficient. -/
theorem cycleFrame_trace_bound (width : Q → ℕ) (U : (j : Q) → Mat (width j) r)
    (orth : ∀ j,(U j).transpose * U j = 1) {L : ℝ} (lp : 0≤L)
    (lev : ∀ j i,frameLeverage (U j) i≤L) (w : List Q) (cover : ∀ j,j∈w) :
    |∑ y : (j : Q) → Fin (width j), ((w.map fun j => vecMulVec (U j (y j)) (U j (y j))).prod).trace| ≤
      r * L^(w.length-Fintype.card Q) := by
  apply cycleFrame_bessel_trace_bound width U _ lp lev w cover
  intro j x
  simpa only [one_mul,mulVec_mulVec,orth,one_mulVec,dotProduct,←sq] using
    (frame_pair (U j) x (U j *ᵥ x)).le

end
end MatrixCompletion.Online.Register.DirectMoment.DirectEven

/-! # Assigning one site to each block of a physical trace partition -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Register Matrix
open scoped BigOperators Classical
noncomputable section
variable {m n a b d k : ℕ}
local notation "E" => Entry m n
local notation "Pos" => Fin (k*(2*d))
local notation "Tuple" => (Fin d → E)

private def traceInputEquiv : (Fin k → Tuple × Tuple) ≃ (Pos → E) where
  toFun := traceSite id
  invFun x j := (fun i => x (wordPositions k d (j,0,i)), fun i => x (wordPositions k d (j,1,i)))
  left_inv a := by funext j; apply Prod.ext <;> funext i <;> simp [traceSite]
  right_inv x := by
    funext j; obtain ⟨⟨i,s,t⟩,rfl⟩ := (wordPositions k d).surjective j
    fin_cases s <;> simp [traceSite]

theorem partition_cost (P : Finpartition (Finset.univ : Finset Pos)) (L : ℝ) :
    (∏ B ∈ P.parts, L^(B.card-1)) = L^(k*(2*d)-P.parts.card) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_tsub_distrib _ (fun B hB => (P.nonempty_of_mem_parts hB).card_pos)]
  simp [P.sum_card_parts]


def tag (P : Finpartition (Finset.univ : Finset Pos)) (g : Fin k × Fin 2) (i : Fin d) :=
  TracePartition.blockTag P (wordPositions k d (g.1,g.2,i))

theorem tag_cover (P : Finpartition (Finset.univ : Finset Pos)) (a : P.parts) :
    ∃ g i,tag P g i=a := by
  obtain ⟨j,hj⟩ := P.nonempty_of_mem_parts a.property
  obtain ⟨⟨p,s,i⟩,rfl⟩ := (wordPositions k d).surjective j
  exact ⟨(p,s),i,Subtype.ext (P.part_eq_of_mem a.property hj)⟩

theorem regroup (P : Finpartition (Finset.univ : Finset Pos)) (C : (Fin d→E) → Mat a b) :
    partitionContraction (traceWord C) (traceSite id) P.parts =
      ∑ y : P.parts→E, (List.ofFn (fun j : Fin k =>
        (C (y ∘ tag P (j,0))).transpose * C (y ∘ tag P (j,1)))).prod.trace := by
  let e := traceInputEquiv (k:=k) (d:=d) (m:=m) (n:=n)
  let F (x : Pos → E) := if ∀B∈P.parts,onBlock x B then traceWord C (e.symm x) else 0
  unfold partitionContraction
  calc
    _ = ∑ u,F (e u) := by
      apply Finset.sum_congr rfl; intro u _
      simp only [F,Equiv.symm_apply_apply]
      simp only [show e u=traceSite id u from rfl]; split_ifs <;> rfl
    _ = ∑ x,F x := e.sum_comp F
    _ = _ := TracePartition.constrained_sum P (fun a => traceWord C (e.symm a))

end
end MatrixCompletion.Online.Register.DirectMoment

/-! The projected matrix units form a Bessel family in the ambient matrix space.
Each repeated visit to one of them therefore costs its leverage in the frame cycle. -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Matrix LocalIsometryProof
open scoped BigOperators Classical
noncomputable section
variable {m n r : ℕ} {M : Mat m n}
local notation "N" => m*n

private def tangentFrame (S : CompactSVD M r) : Mat N N :=
  fun e => entryVector (projectedEntry S (finProdFinEquiv.symm e))

private theorem tangentFrame_bessel (S : CompactSVD M r) : EnergyBound (tangentFrame S) 1 := by
  intro x
  have ip (e : Entry m n) : ∑ j, entryVector (projectedEntry S e) j * x j =
      tangentProj S (entryMatrix x) e.1 e.2 := by
    conv_lhs => rw [← entryVector_entryMatrix x]
    exact (entryVector_dot _ _).trans (projectedEntry_pairing S e.1 e.2 _)
  change (∑ e : Fin N, (∑ j, entryVector (projectedEntry S (finProdFinEquiv.symm e)) j * x j)^2) ≤ _
  simp_rw [ip]
  change (∑ e, entryVector (tangentProj S (entryMatrix x)) e ^ 2) ≤ _
  rw [entryVector_energy, one_mul, show (∑ j, x j ^ 2) = frobeniusNorm (entryMatrix x)^2 by
    rw [←entryVector_energy, entryVector_entryMatrix]]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (tangentProj_contraction S _) 2

/-- A word in projected matrix units is already a cycle of symmetric rank-one factors.
The trace dimension is the full rectangular ambient dimension. -/
theorem endpoint_cycle_contraction (S : CompactSVD M r) {μ : ℝ} (hμ : 0≤μ)
    (inc : Incoherent S μ) (k : ℕ) :
    ContractionTest k 1 (fun v : Fin 1 → Entry m n => entryOuter S (v 0)) id
      (μ*r/m+μ*r/n) ((N : ℕ) : ℝ) := by
  let L := μ*r/m+μ*r/n
  have lp : 0 ≤ L := by dsimp [L]; positivity
  have leverage (i : Fin N) : frameLeverage (tangentFrame S) i ≤ L :=
    (entryVector_energy _).trans_le (projectedEntry_energy_le S inc _ _)
  intro P _
  let w := (List.finRange k).flatMap fun i => [tag P (i,0) 0, tag P (i,1) 0]
  have cover (b : P.parts) : b ∈ w := by
    obtain ⟨⟨i,s⟩,t,hs⟩ := tag_cover P b
    have ht : t=0 := Subsingleton.elim _ _
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
    fin_cases s <;> simp_all
  have len : w.length = k*2 := by simp [w,List.length_flatMap]
  have frame := DirectEven.cycleFrame_bessel_trace_bound (fun _ : P.parts => N)
    (fun _ => tangentFrame S) (fun _ => tangentFrame_bessel S) lp (fun _ => leverage) w cover
  rw [regroup,partition_cost]
  let e := Equiv.piCongrRight (fun _ : P.parts => (finProdFinEquiv : Entry m n ≃ Fin N))
  rw [←e.symm.sum_comp]
  convert frame using 1
  · congr 1
    apply Finset.sum_congr rfl; intro y _
    simp [w,List.ofFn_eq_map,List.flatMap_def,List.prod_flatten,
      e,entryOuter,tangentFrame,List.map_map,Function.comp_def,Matrix.transpose_vecMulVec]
  · simp [len,L]

end
end MatrixCompletion.Online.Register.DirectMoment

/-! # Dyadic trace order at the original single-log sampling scale -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ m n d : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂

theorem norm_pow_le_trace (X : Mat m n) (l : ℕ) :
    ‖X‖^(2*2^l) ≤ ((X.transpose*X)^(2^l)).trace := by
  let G := X.transpose*X
  have pos : G.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self X
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pos.pow (2^l)).nonneg
  have op : ‖B‖ ≤ frobeniusNorm B := (operatorNormLE_iff_l2_norm ..).mp
    (Fluctuations.operatorNormLE_of_energy (Real.sqrt_nonneg _) le_rfl)
  have bound : ‖G^(2^l)‖ ≤ (G^(2^l)).trace := by
    rw [hB]; change ‖Bᴴ*B‖ ≤ (Bᴴ*B).trace
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    exact (pow_le_pow_left₀ (norm_nonneg _) op 2).trans_eq (frobeniusNorm_sq B)
  have sqn : ‖G‖ = ‖X‖^2 := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial, sq] using Matrix.l2_opNorm_conjTranspose_mul_self X
  simpa only [IsSelfAdjoint.norm_pow_two_pow (show IsSelfAdjoint G from pos.1), sqn, ← pow_mul] using bound

end
end MatrixCompletion.Online.Register
