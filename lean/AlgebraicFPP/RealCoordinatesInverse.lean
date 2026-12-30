import SharedGK.Modules.Basic
import AlgebraicFPP.TransportRealAdjoint

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

open RationalComodule ABPTV.InvariantDifferentials

private theorem eq_of_actions (Q' : CartanPair A h) (hθ : Q'.theta = Q.theta)
    (hi : Q'.inclusion = Q.inclusion) (ha : Q'.adjoint = Q.adjoint) : Q' = Q := by
  cases Q'
  cases Q
  dsimp only at hθ hi ha
  cases hθ
  cases hi
  cases ha
  rfl

/-- Returning along the inverse real isomorphism restores the given
Cartan pair, including its algebraic adjoint action. -/
theorem inRealCoordinates_inverse :
    inRealCoordinates e.symm (inRealCoordinates e Q) = Q := by
  apply eq_of_actions Q
  · ext x
    change e (e.symm (Q.theta (e (e.symm x)))) = Q.theta x
    rw [e.apply_symm_apply,e.apply_symm_apply]
  · ext t
    exact inRealCoordinates_inclusion e Q t
  · apply TauCeti.Comodule.ext
    apply LinearMap.ext
    intro x
    let T := (E).toLinearEquiv.rTensor (ℂ ⊗[ℝ] A)
    let V := inRealCoordinates e Q
    let Y := inRealCoordinates e.symm V
    have h : T.symm (Y.adjoint.coact x) = V.adjoint.coact ((E).symm x) :=
      inRealCoordinates_coact e.symm V x
    exact (T.apply_symm_apply _).symm.trans ((congrArg T h).trans
      ((inRealCoordinates_coact e Q ((E).symm x)).trans
        (congrArg Q.adjoint.coact ((E).apply_symm_apply x))))

end CartanPair
end ClassicalFPP
