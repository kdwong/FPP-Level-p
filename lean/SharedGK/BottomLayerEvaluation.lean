import SharedGK.CompactNaturality
import SharedGK.CompactSource
import SharedGK.BottomLayerMap

/-! Evaluation identifies the compact morphisms defining the bottom layer. -/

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

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb
local notation "π" => positiveProjection Q hb
local notation "o" => opposed Q hb

local notation "b" => compactAtLevi C
local notation "s" => HarishChandraPair.CompactMap.subpair (compactMap Q ha hb) h b

open GKModule

local notation "P₀" => P.compactLiePair C.ambientPoints
local notation "Q₀" => Q.compactLieAtLeviGroup C.ambientPoints
local notation "T" => compactPresentation C
local notation "U" => compactAtLeviPresentation C
local notation "E" => ambientIdentity ha P
local notation "F" => restrictedIdentity Q hb
local notation "E₀" => GKModule.presentation (P := P₀) T
local notation "F₀" => GKModule.presentation (P := Q₀) U
local notation "u" => Q.compactPairRestriction
local notation "u₀" => Q.compactLiePairRestriction C.ambientPoints
local notation "c" => Q.restriction.toCoalgHom.toLinearMap
local notation "dP" => P.compactLiePair_preservesBracket C.ambientPoints
local notation "dQ" => Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints
local notation "iP" => P.compactLiePair_inclusion C.ambientPoints
local notation "iQ" => Q.compactLieAtLeviGroup_inclusion C.ambientPoints
local notation "aP" => P.compactLiePair_adjoint C.ambientPoints
local notation "aQ" => Q.compactLieAtLeviGroup_adjoint C.ambientPoints
local notation "K₁" => restrictLieFunctor P.k.incl iP aP
local notation "K₂" => restrictLieFunctor P.k.incl iQ aQ

local notation "a" => HarishChandraPair.Stable.intersection b q
local notation "K₀" => Q.oppositeParabolic.comap P.k.incl
local notation "W" => leviIdentity Q hb
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 60000
variable (Z : GKModule.{0} Q.leviPair)
local notation "V" => Functor.obj (Equivalence.functor W) Z
local notation "V₀" => Functor.obj (HarishChandraPair.Stable.Projection.twist π) V
local notation "X" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "N" => Q.compactOppositeInducedPair C.ambientPoints Z C.leviPoints
local notation "D₀" => Q.compactOppositeCoefficient C.ambientPoints Z C.leviPoints
local notation "S" => Q.oppositeInducedCompactSubmodule C.ambientPoints Z
local notation "M" => GKModule.StableSubmodule.asGKModule S

local notation "Γ₁" => zuckermanDerived dP dQ c Q.degree
local notation "Γ₂" => HarishChandraPair.CompactMap.rightZuckerman r Q.degree
local notation "Γ₃" => HarishChandraPair.CompactMap.rightZuckerman s Q.degree
local notation "δ" => normalizedCoinductionIdentity Q hb
local notation "ζ" => zuckermanIdentity Q ha hb Q.degree
local notation "μ" => Q.rightCohomologicalInduction_compactLieIso C.ambientPoints
  C.leviPoints Q.degree Z
local notation "X₀" => Functor.obj Q.normalizedCoinductionFunctor Z
local notation "J₀" => rightInductionIso Q ha hb Q.degree Z

/-- The isomorphism on the sources of the two bottom-layer morphisms. -/
def compactDerivedIso : compactDerived C V ≅ compactInduced C Z :=
  (Γ₃).mapIso (compactSourceIso C Z) ≪≫ (compactEvaluation C Q.degree).symm.app M

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_target :
    (h).restrict.map (J₀).hom =
      (h).restrict.map ((ζ).hom.app X₀) ≫
        (h).restrict.map ((Γ₂).map ((δ).hom.app Z)) := by
  rw [← Functor.map_comp]
  exact congrArg (h).restrict.map (composeIdentity_hom_app δ ζ Z)

set_option backward.isDefEq.respectTransparency false in
/-- Under the canonical identification of their sources the direct morphism
and the morphism calculated by coactions agree. -/
theorem bottomLayer_evaluation :
    bottomLayerOnGK C V = (compactDerivedIso C Z).hom ≫ bottomLayerMap C Z := by
  unfold bottomLayerOnGK bottomLayerMap
  rw [compactComparison_evaluation C Z, comparison_target C Z]
  exact compactNaturality C Q.degree X₀ (compactSourceIso C Z).hom
    (compactCoefficientMap C Z) ((δ).hom.app Z)

/-- The two constructions have the same image as subspaces of the
right cohomologically induced module. -/
theorem bottomLayerOnGK_range :
    LinearMap.range (GK.linear (bottomLayerOnGK C V)) =
    LinearMap.range (GK.linear (bottomLayerMap C Z)) := by
  rw [bottomLayer_evaluation C Z]
  exact LinearMap.range_comp_of_range_eq_top (GK.linear (bottomLayerMap C Z))
    (LinearMap.range_eq_top.mpr (GK.surjective (compactDerivedIso C Z).hom))

end ClassicalFPP.ABPTV
