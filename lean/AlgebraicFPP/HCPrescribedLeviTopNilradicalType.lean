import ClassicalFPP.PrescribedLeviTopNilradicalType
import AlgebraicFPP.HCForms

noncomputable section

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour (characterTwistLeviType)
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (M : Representations.{u} P.pairCoordinates)

local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "hB" => C.leviPoints
local notation "hC" => C.ambientPoints
local notation "χ" => Q.noncompactDeterminantCharacter hC hB
set_option hygiene false in
local notation "Y" =>
  (show Representations.{u} Q.ambientPair from Representations.restrictCompact Q.compactPairRestriction M)
local notation "J" => Q.nilradicalComplexAtLevi hB (Y)

variable (X : Langlands.HarishChandra.HC.{u} ρX.pair)

abbrev exists_compactLeviType_in_topNilradicalCocycles_hc :=
  C.exists_compactLeviType_in_topNilradicalCocycles_pair (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

end ClassicalFPP.BottomLayerCartan
