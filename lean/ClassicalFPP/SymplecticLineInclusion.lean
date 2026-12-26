import ClassicalFPP.SymplecticLineProduct
import Mathlib.Algebra.Group.Pi.Lemmas

/-! The inclusion of one prescribed symplectic line and change of coefficients. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP

variable (I : Type*) [Fintype I] [DecidableEq I]
  (R : Type*) [CommRing R]

/-- The original coordinate-line inclusion, with identity on the
complement of the prescribed line. -/
def symplecticLineInclusion (i : I) : Matrix.symplecticGroup (Fin 1) R →*
    Matrix.symplecticGroup I R :=
  (symplecticLineProduct I R).comp
    (MonoidHom.mulSingle (fun _ : I ↦ Matrix.symplecticGroup (Fin 1) R) i)

variable {S : Type*} [CommRing S]

/-- The prescribed line inclusion commutes with every change of the
coefficient ring. -/
theorem symplecticLineInclusion_map (i : I) (f : R →+* S)
    (g : Matrix.symplecticGroup (Fin 1) R) :
    (symplecticLineInclusion I R i g).val.map f =
      (symplecticLineInclusion I S i
        ⟨g.val.map f, SymplecticGroup.map_mem g.property f⟩).val := by
  let gR : I → Matrix.symplecticGroup (Fin 1) R := Pi.mulSingle i g
  let gS : I → Matrix.symplecticGroup (Fin 1) S :=
    Pi.mulSingle i ⟨g.val.map f, SymplecticGroup.map_mem g.property f⟩
  have h : (fun j : I ↦ (gR j).val.map f) = (fun j : I ↦ (gS j).val) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [gR, gS, Pi.mulSingle_eq_same]
    · simp only [gR, gS, Pi.mulSingle_eq_of_ne hji, OneMemClass.coe_one,
        Matrix.map_one _ (map_zero f) (map_one f)]
  change (symplecticLineProductMatrix I R gR).map f = symplecticLineProductMatrix I S gS
  calc
    _ = Matrix.reindexRingEquiv S (symplecticLineIndices I)
        (Matrix.blockDiagonal (fun j : I ↦ (gR j).val.map f)) :=
      congrArg (fun M ↦ Matrix.reindexRingEquiv S (symplecticLineIndices I) M)
        (Matrix.blockDiagonal_map (fun j : I ↦ (gR j).val) f (map_zero f))
    _ = _ := congrArg (fun z ↦ Matrix.reindexRingEquiv S (symplecticLineIndices I)
      (Matrix.blockDiagonal z)) h

end ClassicalFPP
