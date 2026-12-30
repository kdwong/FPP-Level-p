import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.RightCohomologicalSubquotientCharacter

/-! Replacing a representative of the infinitesimal character in the lowest-type correspondence. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {X : HC.{0} ρP.pair} {μ a : C.Weight}

/-- An assertion about the inducing parameter may be established at any
representative of the infinitesimal character of the fixed Levi module. -/
theorem exists_with_parameter (Z : CorrespondingLeviDatum C X μ a)
    (ξ : Module.Dual ℂ Q.C.h) (hξ : Q.HasLeviInfinitesimalCharacter Z.inducing ξ)
    (F : Module.Dual ℂ Q.C.h → Prop) (hF : F ξ) :
    ∃ W : CorrespondingLeviDatum C X μ a, F W.parameter :=
  ⟨{ Z with
      parameter := ξ
      character := hξ
      character_shift := Q.rightCohomologicalSubquotient_hasInfinitesimalCharacter
        C.ambientPoints C.ambientConnected Z.inducing ξ hξ Q.degree Z.selected }, hF⟩

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
