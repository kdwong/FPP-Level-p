import ClassicalFPP.NilradicalTopHighestVectors
import AlgebraicFPP.HCForms

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (M : Representations.{u} P.pairCoordinates)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "Y" => Representations.restrictCompact Q.compactPairRestriction M
local notation "Xₖ" => (restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)).obj M
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

private local instance compactCartanFinite : FiniteDimensional ℂ Q.C.h :=
  Module.Finite.of_injective (Q.C.h.incl.toLinearMap : Q.C.h →ₗ[ℂ] 𝔤) Subtype.val_injective

private local instance nilradicalFinite : FiniteDimensional ℂ Q.u :=
  Module.Finite.of_injective (Q.u.incl.toLinearMap : Q.u →ₗ[ℂ] 𝔤) Subtype.val_injective

variable (X : Langlands.HarishChandra.HC.{u} ρX.pair)

abbrev compactHighestVector_of_leviMap_annihilated_hc :=
  C.compactHighestVector_of_leviMap_annihilated_pair (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

abbrev compactHighestVectorSpace_hc := C.compactHighestVectorSpacePair (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

abbrev compactMultiplicityHighestVectorEquiv_hc :=
  C.compactMultiplicityHighestVectorEquiv_pair (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

abbrev exists_compactHighestVectorMap_of_topNilradicalCycles_with_evaluation_hc :=
  C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair_with_evaluation (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

abbrev exists_compactHighestVectorMap_of_topNilradicalCycles_hc :=
  C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
end ClassicalFPP.BottomLayerCartan
