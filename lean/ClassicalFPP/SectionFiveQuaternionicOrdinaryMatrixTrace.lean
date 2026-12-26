import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLie
import Mathlib.LinearAlgebra.Trace

/-! Defining matrix traces in the prescribed quaternionic symplectic frame. -/

noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 50000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv s m

/-- The prescribed symplectic frame acts by conjugation on the whole
defining matrix algebra, including products of Lie algebra elements. -/
def quaternionicOrdinaryCanonicalMatrixEquiv :
    Matrix (O ⊕ O) (O ⊕ O) ℂ ≃ₐ[ℂ] Matrix (A ⊕ A) (A ⊕ A) ℂ :=
  Matrix.toLinAlgEquiv'.trans (((F).conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv')

/-- The established symplectic Lie equivalence is the restriction of
this same matrix conjugation. -/
theorem quaternionicOrdinaryCanonicalMatrixEquiv_lie (X : Symplectic.sp O ℂ) :
    quaternionicOrdinaryCanonicalMatrixEquiv s m X.val = ((Q) X).val := rfl

/-- The defining trace pairing is unchanged in the prescribed frame. -/
theorem quaternionicOrdinaryCanonicalLieEquiv_trace_pair (X Y : Symplectic.sp O ℂ) :
    Matrix.trace (((Q) X).val * ((Q) Y).val) = Matrix.trace (X.val * Y.val) := by
  let C := quaternionicOrdinaryCanonicalMatrixEquiv s m
  calc
    _ = Matrix.trace (C X.val * C Y.val) := by
      rw [quaternionicOrdinaryCanonicalMatrixEquiv_lie,
        quaternionicOrdinaryCanonicalMatrixEquiv_lie]
    _ = Matrix.trace (C (X.val * Y.val)) := congrArg Matrix.trace (C.map_mul _ _).symm
    _ = _ := Matrix.trace_map C _

end ClassicalFPP.SectionFive
