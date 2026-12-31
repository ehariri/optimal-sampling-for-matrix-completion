import Fast.RectCore
import Fast.RectQR
import Fast.RectCoreEntries

/-!
# Compressing to two small physical spaces

The restricted factors and the rectangular input determine one small
rectangular matrix. The two regularized systems use that matrix and
its transpose, with no ambient coefficients.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectQR
noncomputable section
namespace Fast.RectCore

variable {N m n l q r c : ℕ} (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N)
    {Y : Sq N} {U : Block N l} {V : Block N q}

def rows (u : Fin m ↪ Fin N) (A : Block N q) := ((embed u)†).comp A

def physical (u : Fin m ↪ Fin N) (v : Fin n ↪ Fin N) (Y : Sq N) :=
  ((embed u)†).comp (Y.comp (embed v))

def matrix (U : Block m l) (T : Block m n) (V : Block n q) :=
  (U†).comp (T.comp V)

theorem adjoint_physical (Y : Sq N) : (physical u v Y)† = physical v u (Y†) := by
  rw [physical,adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc,physical]

variable {u v}

theorem rows_recover (h : Rows u U) : (embed u).comp (rows u U) = U :=
  reconstruct_rows u h

theorem rows_ortho (h : Rows u U) (ho : Ortho U) : Ortho (rows u U) := by
  intro x
  rw [← embed_ortho u, ← comp_apply, rows_recover h, ho]

theorem physical_recover (hL : Rows u Y) (hR : Rows v (Y†)) :
    (embed u).comp ((physical u v Y).comp ((embed v)†)) = Y := by
  have he : (Y.comp (embed v)).comp ((embed v)†) = Y := by
    have h := congrArg (fun Z : Sq N => Z†) (rows_recover hR)
    simpa only [rows,adjoint_comp,adjoint_adjoint] using h
  rw [physical, ← comp_assoc, ← comp_assoc (embed u), comp_assoc (embed u), reconstruct_rows u
    (hL.comp (embed v)), he]

theorem physical_apply (hL : Rows u Y) (hR : Rows v (Y†)) (A : Block N q) :
    Y.comp A = (embed u).comp ((physical u v Y).comp (rows v A)) := by
  conv_lhs => rw [← physical_recover hL hR]
  rw [comp_assoc, comp_assoc, rows]

theorem matrix_eq (hU : Rows u U) (hV : Rows v V) (Y : Sq N) :
    matrix (rows u U) (physical u v Y) (rows v V) = matrix U Y V := by
  have he : ((rows u U)†).comp ((embed u)†) = U† := by
    rw [← adjoint_comp, rows_recover hU]
  rw [matrix, physical, comp_assoc ((embed u)†), comp_assoc Y, rows_recover hV,
    ← comp_assoc ((rows u U)†), he, matrix]

theorem compression_forward (U : Block N l) (Y : Sq N) (V : Block N q) :
    ((onto U).comp Y).comp V = U.comp (matrix U Y V) := by
  simp only [onto, matrix, comp_assoc]

theorem compression_backward (ho : Ortho U)
    (hs : (off V).comp ((Y†).comp U) = 0) :
    (((onto U).comp Y)†).comp U = V.comp ((matrix U Y V)†) := by
  rw [adjoint_comp, onto_adjoint, comp_assoc, onto, comp_assoc, ho.gram, comp_id,
    matrix, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  rw [split, sub_eq_zero] at hs
  exact hs

theorem forward (hU : Rows u U) (hV : Rows v V) (Y : Sq N) :
    ((onto U).comp Y).comp V = U.comp (matrix (rows u U) (physical u v Y) (rows v V)) := by
  rw [matrix_eq hU hV, compression_forward]

theorem backward (hU : Rows u U) (hV : Rows v V) (ho : Ortho U)
    (hs : (off V).comp ((Y†).comp U) = 0) :
    (((onto U).comp Y)†).comp U =
      V.comp ((matrix (rows u U) (physical u v Y) (rows v V))†) := by
  rw [matrix_eq hU hV, compression_backward ho hs]

end Fast.RectCore
