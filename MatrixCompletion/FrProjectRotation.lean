import MatrixCompletion.FrProjectRestriction
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section

def Rot (R : Equiv.Perm (Fin 4)) (X : Mat 4 2) (u v : ℝ) : Prop :=
  u^2+v^2=1 ∧ ∀ j, X (R 2) j = u*X (R 0) j - v*X (R 1) j ∧
    X (R 3) j = v*X (R 0) j + u*X (R 1) j

def regular (R : Equiv.Perm (Fin 4)) (X : Mat 4 2) (j : Fin 2) :=
  (∀ i, X (R i) j ≠ 0) ∧ X (R 1) j + X (R 3) j ≠ 0

def param (R : Equiv.Perm (Fin 4)) (X : Mat 4 2) (j : Fin 2) :=
  (X (R 0) j + X (R 2) j)/(X (R 1) j + X (R 3) j)

def triple (R : Equiv.Perm (Fin 4)) (X : Mat 4 2) (u v : ℝ) : Triple :=
  (v/(1+u), param R X 0,param R X 1)

def same (R : Equiv.Perm (Fin 4)) (X Y : Mat 4 2) (j : Fin 2) :=
  ∃ w : ℝ, w ≠ 0 ∧ ∀ i, X (R i) j = Y (R i) j * w

end
end MatrixCompletion.Nonadaptive.Four
