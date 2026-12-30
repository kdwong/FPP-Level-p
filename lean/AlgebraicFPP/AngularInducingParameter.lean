import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCObject

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.BottomLayerCartan
open ABPTV RationalComodule

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [S : Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) {X : HC.{0} R.pair}

local notation "Rₗ" => ProperThetaStableParabolic.leviPresentation Q

/-- A shifted infinitesimal character attached to the prescribed
lowest compact weight. This specifies an inducing constituent, without
choosing a representative by a lowest-type correspondence theorem. -/
def IsInducingParameter (X : HC.{0} R.pair) (μ : C.Weight)
    (ξ : Module.Dual ℂ Q.C.h) : Prop :=
  ∃ (Y : HC.{0} (Rₗ).pair) (τ : LeviCompactType B),
    Simple Y ∧ C.IsLeviHighestWeight τ (μ - C.noncompactShift) ∧
    τ.Occurs (inCoordinates (Rₗ) Y).coaction ∧
    Nonempty (BottomLayerSubquotient Q (inCoordinates (Rₗ) Y) X) ∧
    Q.HasLeviInfinitesimalCharacter (inCoordinates (Rₗ) Y) (ξ - Q.rhoU)

end ClassicalFPP.BottomLayerCartan
