import ClassicalFPP.OrdinaryInductionGeometry
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Point actions for the full compact restrictions in ordinary induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (I : InductionGeometry G O T)

/-- Restricting the original adjoint action to the common compact
Cartan is the same as first restricting to the full ordinary compact
Levi and then evaluating the same point. -/
theorem outerRestriction_pointAction
    (f : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] O)
    (hf : I.data.outer.parabolicData.compact.coordinate = f)
    (p : T →ₐ[ℂ] ℂ) (v : ℂ ⊗[ℝ] g₀) :
    atPoint (p.comp I.cartanRestriction.toAlgHom) P.adjoint v =
      atPoint (p.comp I.data.cartan.compact.coordinate.toAlgHom)
        (coordinateRestrictedPair P.pairCoordinates f).adjoint v := by
  subst f
  change atPoint ((p.comp I.data.cartan.compact.coordinate.toAlgHom).comp
      I.data.outer.parabolicData.compact.coordinate.toAlgHom) P.adjoint v = _
  exact (pairCoordinate_corestrict_atPoint
    I.data.outer.parabolicData.compact.coordinate P.adjoint
    (p.comp I.data.cartan.compact.coordinate.toAlgHom) v).symm

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
