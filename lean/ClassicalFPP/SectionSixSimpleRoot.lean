import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SimpleViolation
import ClassicalFPP.BottomLayerApplications

/-! A simple coroot violation on the shifted Cartan of the selected Levi. -/

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q} {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement P)

/-- The root and the positive system are transported together, so the
coordinates of the shifted inducing parameter need not be dominant. -/
theorem selected_simpleViolation (Λ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) (hout : Λ.OutsideFPP) :
    ∃ α pos, SimpleViolation Q.C.rootSystem ((I.selectedLevi h23).parameter + Q.rhoU) α pos := by
  let _ : Nontrivial X.obj.V := I.irreducible.1
  obtain ⟨z, hz⟩ := exists_ne (0 : X.obj.V)
  have hc : Q.C.centralCharacter ((I.selectedLevi h23).parameter + Q.rhoU) =
      Q.C.centralCharacter Λ.val.val := by
    ext a
    exact smul_left_injective ℂ hz (((I.selectedLevi h23).character_shift a z).symm.trans (hχ a z))
  exact character_simpleViolation Q.C Λ _ hc hout

end ClassicalFPP.SectionSix
