import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 465000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan
open RationalComodule Representations

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {X : HC.{0} ρP.pair} {μ a : C.Weight}

/-- The comparison of signatures depends on the inducing module, the
chosen compact weight and the bottom-layer realization. It is unchanged
by replacing the representative of the infinitesimal character. -/
theorem signatures_at_parameter (Z : ABPTV.CorrespondingLeviDatum C X μ a)
    (ν : Module.Dual ℂ Q.C.h) (hc : Q.HasLeviInfinitesimalCharacter Z.inducing ν)
    (hs : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter (ν + Q.rhoU)))
    (h : Z.HasBottomLayerSignatures) :
    ABPTV.CorrespondingLeviDatum.HasBottomLayerSignatures
      ({ Z with parameter := ν, character := hc, character_shift := hs } :
        ABPTV.CorrespondingLeviDatum C X μ a) := by
  unfold ABPTV.CorrespondingLeviDatum.HasBottomLayerSignatures
  exact h

end ClassicalFPP.BottomLayerCartan
