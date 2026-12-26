import SharedGK.CompactBaseChange
import SharedGK.RightInduction
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.RationalCompactCompleteReducibility

/-! The compact Lie algebra with both compact group actions. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

abbrev compactStable : (H).Stable P.k :=
  (R).stable (P.compactLiePair C.ambientPoints).toGKCoordinates
    (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

abbrev compactPresentation : (P.compactLiePair C.ambientPoints).toGKCoordinates.Presentation :=
  (R).subalgebra (P.compactLiePair C.ambientPoints).toGKCoordinates
    (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)


local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb
local notation "π" => positiveProjection Q hb
local notation "o" => opposed Q hb

/-- The compact algebra with the restricted action of the compact Levi. -/
abbrev compactAtLevi : (restricted Q hb).Stable P.k :=
  (restrictedPresentation Q hb).stable (Q.compactLieAtLeviGroup C.ambientPoints).toGKCoordinates
    (Q.compactLieAtLeviGroup_inclusion C.ambientPoints)
    (Q.compactLieAtLeviGroup_adjoint C.ambientPoints)

abbrev compactAtLeviPresentation :
    (Q.compactLieAtLeviGroup C.ambientPoints).toGKCoordinates.Presentation :=
  (restrictedPresentation Q hb).subalgebra
    (Q.compactLieAtLeviGroup C.ambientPoints).toGKCoordinates
    (Q.compactLieAtLeviGroup_inclusion C.ambientPoints)
    (Q.compactLieAtLeviGroup_adjoint C.ambientPoints)

end ClassicalFPP.ABPTV
