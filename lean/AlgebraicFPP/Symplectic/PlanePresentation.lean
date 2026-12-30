import AlgebraicFPP.Symplectic.PlaneTangent
import AlgebraicFPP.Symplectic.PlaneAdjoint
import AlgebraicFPP.Symplectic.PlaneRealPoints
import SharedGK.ParabolicPairs.InductionPairs

/-! The Harish-Chandra pair of the full orthogonal plane. -/

noncomputable section
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "Q" => planeOrthogonalIsotropicForm

open ABPTV TauCeti.GeneralLinear

/-- The compact group is the full orthogonal plane. The diagonal
tangent acts on the traceless Lie algebra by its commutator. -/
instance (priority := 100) planeRationalPresentation : planeRationalPair.Presentation := by
  letI : Algebra.FiniteType ℂ O := by
    let q := CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℂ 2)
      (bilinearStabilizerHopfIdeal (Q))
    exact Algebra.FiniteType.of_surjective q.hom.toAlgHom
      (CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra ℂ 2)
        (bilinearStabilizerHopfIdeal (Q)))
  let K := of_pair planeRationalPair planeOrthogonal_reductive
    planeOrthogonalCompactInclusion_injective planeOrthogonalAdjoint_bracket
    planeOrthogonalAdjoint_differential
    (planeRationalPair.inclusion_conjugateTangent planeOrthogonalAdjoint_bracket
      planeOrthogonalAdjoint_differential planeLie_center)
  exact present K planeRationalPair rfl rfl

end ClassicalFPP.SectionFour.RealPlane
