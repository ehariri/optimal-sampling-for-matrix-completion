import Fast.RectCoreTrace

/-!
# Equality of the stored factors after the width test

A packed pair records the width and both thin factors. We compare
the physical and ambient computations before applying the readout.
Both outcomes of the width test are included.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectQR
noncomputable section
namespace Fast.RectCore

variable {N m n q l r c : ℕ} {s : State N r} {Y : Sq N} {g : Gaussian.Draw N r}

abbrev Record (m n : ℕ) := Σ k, Block m k × Block n k

def record (z : RectCost.Factors m n r) : Record m n := ⟨z.width,z.L,z.W⟩
def ambient (z : Trajectory.Pair N r) : Record N N := ⟨z.l,z.L,z.W⟩

theorem record_inj : Function.Injective (record (m := m) (n := n) (r := r)) := by
  rintro ⟨k,L,W,hW,hk⟩ ⟨j,M,V,hV,hj⟩ h
  have he : k = j := congrArg Sigma.fst h
  subst j
  have hp : (L,W) = (M,V) := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rfl

def liftRecord (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N) (z : Record m n) : Record N N :=
  ⟨z.1,(embed u).comp z.2.1,(embed v).comp z.2.2⟩

theorem liftRecord_inj (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N) :
    Function.Injective (liftRecord u v) := by
  let f (z : Record N N) : Record m n := ⟨z.1,rows u z.2.1,rows v z.2.2⟩
  have he : Function.LeftInverse f (liftRecord u v) := by
    rintro ⟨k,L,W⟩
    simp only [f,liftRecord,rows,← comp_assoc,(embed_ortho u).gram,(embed_ortho v).gram,id_comp]
  exact he.injective

theorem lift_restrict {u : Fin m ↪ Fin N} {v : Fin n ↪ Fin N}
    {z : Trajectory.Pair N r} (hz : RectTrajectory.OnPair u v z) :
    liftRecord u v (record (RectCost.restrict hz)) = ambient z := by
  change (⟨z.l,(embed u).comp (rows u z.L),(embed v).comp (rows v z.W)⟩ : Record N N) = _
  rw [rows_recover hz.1, rows_recover hz.2]
  rfl

def emit (r : ℕ) (a : ℝ) (L : Factor m) (R : Factor n) (F : Block m n) : Record m n :=
  if L.1 ≤ r ∧ R.1 ≤ r then
    ⟨R.1, a • (onto L.2).comp (F.comp R.2), R.2⟩
  else ⟨0,0,0⟩

set_option maxRecDepth 3000 in
theorem ambient_next (d : Computation s Y c g) (h : Setup N r c) (a : ℝ) :
    ambient (Trajectory.Pair.next d h a) =
      emit r a (factor (d.leftBasis h).Q) (factor (d.rightBasis h).Q) (d.raw h) := by
  simp only [Trajectory.Pair.next,emit,factor]
  split <;> rfl

theorem finish_record (r c : ℕ) (a : ℝ) (U : Block m l) (V : Block n q) (D : Block l q) :
    record (finish r c a U V D) =
      emit r a (factor (candidate U D (Pivot.count (2*r) c)).Q)
        (factor (candidate V (D†) (Pivot.count (2*r) c)).Q)
        (liftedRaw U V D (Pivot.count (2*r) c) c) := by
  simp only [finish,emit,factor]
  split <;> rfl

private theorem projected_lift {E : Block N m} {F : Block N n}
    (he : Ortho E) (hf : Ortho F) (L : Block m l) (R : Block n q) (B : Block m n) :
    (onto (E.comp L)).comp ((E.comp (B.comp (F†))).comp (F.comp R)) =
      E.comp ((onto L).comp (B.comp R)) := by
  simp only [onto,adjoint_comp,comp_assoc]
  rw [← comp_assoc (F†) F, hf.gram, id_comp, ← comp_assoc (E†) E, he.gram, id_comp]

theorem emit_lift (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N)
    (r : ℕ) (a : ℝ) (L : Block m l) (R : Block n q) (B : Block m n) :
    emit r a (factor ((embed u).comp L)) (factor ((embed v).comp R))
        ((embed u).comp (B.comp ((embed v)†))) =
      liftRecord u v (emit r a (factor L) (factor R) B) := by
  simp only [emit,factor]
  split
  · simp only [liftRecord, projected_lift (embed_ortho u) (embed_ortho v), comp_smul]
  · simp only [liftRecord,comp_zero]

theorem candidate_map {E : Block N m} (he : Ortho E)
    (U : Block m l) (D : Block l q) (t : ℕ) :
    factor (candidate (E.comp U) D t).Q = factor (E.comp (candidate U D t).Q) := by
  unfold candidate
  rw [comp_assoc E, comp_assoc E, qr_map he]

theorem raw_map (E : Block N m) (F : Block N n)
    (U : Block m l) (V : Block n q) (D : Block l q) (t c : ℕ) :
    liftedRaw (E.comp U) (F.comp V) D t c =
      E.comp ((liftedRaw U V D t c).comp (F†)) := by
  simp only [liftedRaw,adjoint_comp,comp_assoc]

def finishRecord (r c : ℕ) (a : ℝ) (Y : Sq N) (U V : Factor N) : Record N N :=
  let D := matrix U.2 Y V.2
  let t := Pivot.count (2*r) c
  emit r a (factor (candidate U.2 D t).Q) (factor (candidate V.2 (D†) t).Q)
    (liftedRaw U.2 V.2 D t c)

theorem emit_eq {r : ℕ} {a : ℝ} {L L' : Factor m} {R R' : Factor n} {F F' : Block m n}
    (hl : L = L') (hr : R = R') (hf : F = F') :
    emit r a L R F = emit r a L' R' F' := by rw [hl,hr,hf]

set_option maxHeartbeats 600000 in
theorem finish_lift (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N)
    (r c : ℕ) (a : ℝ) (Y : Sq N) (U : Block m l) (V : Block n q) :
    finishRecord r c a Y (factor ((embed u).comp U)) (factor ((embed v).comp V)) =
      liftRecord u v (record (finish r c a U V (matrix U (physical u v Y) V))) := by
  have hd : matrix ((embed u).comp U) Y ((embed v).comp V) = matrix U (physical u v Y) V := by
    simp only [matrix, physical, adjoint_comp, comp_assoc]
  let D := matrix ((embed u).comp U) Y ((embed v).comp V)
  let t := Pivot.count (2*r) c
  change emit r a (factor (candidate ((embed u).comp U) D t).Q)
    (factor (candidate ((embed v).comp V) (D†) t).Q)
    (liftedRaw ((embed u).comp U) ((embed v).comp V) D t c) = _
  unfold D
  rw [hd, finish_record]
  exact (emit_eq (candidate_map (embed_ortho u) _ _ _) (candidate_map (embed_ortho v) _ _ _)
    (raw_map _ _ _ _ _ _ _)).trans (emit_lift u v _ _ _ _ _)

end Fast.RectCore
