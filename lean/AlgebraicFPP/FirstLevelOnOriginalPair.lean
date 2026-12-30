import SharedGK.Modules.Basic
import AlgebraicFPP.RealCoordinatesInverse
import AlgebraicFPP.TransportFirstLevelAssertion
import AlgebraicFPP.FirstLevelChoices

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

open ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- Return to the original compact pair after choosing matrix coordinates
on its real Lie algebra. This preserves the given compact algebraic group
and applies to every linear isogeny type. -/
theorem firstLevel_on_original_pair (K : CompactRealization A)
    (hr : Q.AdjointDefinedOverReal) (ho : Q.CompactOrbits)
    (D : CompactWeightData (inRealCoordinates e Q)) (J : PositiveCartan (ℂ ⊗[ℝ] g))
    (hD : D.HasKillingNorm) (hF : FirstLevelAssertion K.linearlyReductive D J)
    (W : CompactWeightData Q) (C : PositiveCartan (ℂ ⊗[ℝ] h)) (hW : W.HasKillingNorm) :
    FirstLevelAssertion K.linearlyReductive W C := by
  have hu := firstLevel_of_real_coordinates e.symm (inRealCoordinates e Q)
    K (inRealCoordinates_real e Q hr) D J hD hF
  rw [inRealCoordinates_inverse] at hu
  obtain ⟨V,hV,h⟩ := hu
  exact h.changeCartans ho hV hW C

end CartanPair
end ClassicalFPP
