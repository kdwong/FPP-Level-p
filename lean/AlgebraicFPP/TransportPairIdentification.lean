import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCartanPair
import ClassicalFPP.SectionTenPairIdentification

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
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

open RationalComodule

theorem inRealCoordinates_identifies :
    SectionTen.Identifies Q.pairCoordinates (inRealCoordinates e Q).pairCoordinates
      (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) E where
  tangent t := by
    change E ((inRealCoordinates e Q).inclusion t) =
      Q.inclusion (coordinateTangentMap (BialgHom.id ℂ (ℂ ⊗[ℝ] A)) t)
    rw [coordinateTangentMap_id]
    exact inRealCoordinates_inclusion e Q t
  adjoint p x :=
    letI := Q.adjoint
    letI := (inRealCoordinates e Q).adjoint
    (atPoint_natural p (c := (inRealCoordinates e Q).adjoint) (d := Q.adjoint)
      (E).toLinearEquiv.toLinearMap (transportHom Q.adjoint (E).toLinearEquiv).map_coact x).symm

end CartanPair
end ClassicalFPP
