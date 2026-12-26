import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights

/-! The existing original matrix action as a Lie homomorphism. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

variable (r : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
  (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)

/-- The Lie homomorphism underlying the established original compact
matrix action is the existing differentiated action composed with the
existing defining Lie equivalence. -/
def quaternionicCompactMatrixLieHom :
    LieAlgebra.Symplectic.sp (Fin r) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := c
  (lieAction V).comp (quaternionicCompactDefiningLieEquiv r).symm.toLieHom

/-- The Lie homomorphism retains the literal original matrix action. -/
theorem quaternionicCompactMatrixLieHom_apply
    (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (v : V) :
    quaternionicCompactMatrixLieHom r c X v = quaternionicCompactMatrixAction r c X v := rfl

end ClassicalFPP.SectionFive
