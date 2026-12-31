import Fast.ComputeProcedure

/-!
# Physical coordinates of the thin frames

A block with zero entries outside a specified injection remains so
under right composition and thin orthogonalization. The two output
frames inherit this property for every power sketch and every draw.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics
noncomputable section
namespace Fast.RectQR

variable {N m n q r c : ℕ} {u : Fin m ↪ Fin N} {v : Fin n ↪ Fin N}
    {A : Block N q} {B : Block N r} {Y : Sq N}

/-- Every output vector is supported on the physical coordinates. -/
def Rows (u : Fin m ↪ Fin N) (A : Block N q) : Prop :=
  ∀ x (i : Fin N), i ∉ Set.range u → A x i = 0

theorem Rows.comp (ha : Rows u A) (D : Block q r) : Rows u (A.comp D) :=
  fun x => ha (D x)

theorem thin_support {S : Submodule ℝ (Row N)} (d : Thin S)
    (hs : ∀ x ∈ S, ∀ i, i ∉ Set.range u → x i = 0) : Rows u d.Q := by
  intro x
  exact hs (d.Q x) (d.range.le ⟨x,rfl⟩)

theorem range_support (ha : Rows u A)
    (x : Row N) (hx : x ∈ LinearMap.range A.toLinearMap) (i : Fin N)
    (hi : i ∉ Set.range u) : x i = 0 := by
  obtain ⟨y,rfl⟩ := hx
  exact ha y i hi

theorem qr_support (ha : Rows u A) : Rows u (Thin.qr A).Q :=
  thin_support _ (range_support ha)

theorem joint_support (ha : Rows u A) (hb : Rows u B)
    (x : Row N) (hx : x ∈ joint A B) (i : Fin N)
    (hi : i ∉ Set.range u) : x i = 0 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [PiLp.add_apply, range_support ha _ hy i hi, range_support hb _ hz i hi, add_zero]

theorem qrJoint_support (ha : Rows u A) (hb : Rows u B) : Rows u (Thin.qrJoint A B).Q :=
  thin_support _ (joint_support ha hb)

theorem powered_support (hy : Rows u Y) (c : ℕ) (A : Block N q) :
    Rows u (powered Y c A) := by
  have h (l : ℕ) : Rows u (Power.sketch Y (Y†) l) := by
    cases l with
    | zero => rw [Power.sketch_zero]; exact hy
    | succ l => rw [Power.sketch_succ]; exact hy.comp _
  exact (h _).comp A

namespace Computation
variable {s : State N r} {g : Gaussian.Draw N r}
    (d : Fast.Numerics.Computation s Y c g) (h : Setup N r c)

theorem basis_support (hL : Rows u Y) : Rows u d.basis.Q :=
  thin_support _ (joint_support (powered_support hL _ _) (powered_support hL _ _))

theorem core_support (hL : Rows u Y) : Rows u d.C :=
  (basis_support d hL).comp _ |>.comp Y

theorem core_adjoint_support (hR : Rows v (Y†)) : Rows v (d.C†) := by
  rw [Fast.Numerics.Computation.C, adjoint_comp]
  exact hR.comp _

theorem left_support (hL : Rows u Y) : Rows u (d.leftBasis h).Q :=
  qr_support ((core_support d hL).comp _)

theorem right_support (hR : Rows v (Y†)) : Rows v (d.rightBasis h).Q :=
  qr_support ((core_adjoint_support d hR).comp _)

end Computation
end Fast.RectQR
