import SharedGK.ComparisonEvaluation
import SharedGK.DirectBottomLayer
import ClassicalFPP.CohomologicalBottomLayerMap

/-! The compact comparison on generators and the compact subspace in opposite induction. -/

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
set_option maxHeartbeats 240000
variable (Z : GKModule.{0} Q.leviPair)
local notation "V" => Functor.obj (Equivalence.functor W) Z
local notation "V₀" => Functor.obj (HarishChandraPair.Stable.Projection.twist π) V
local notation "X" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "N" => Q.compactOppositeInducedPair C.ambientPoints Z C.leviPoints
local notation "D₀" => Q.compactOppositeCoefficient C.ambientPoints Z C.leviPoints
local notation "S" => Q.oppositeInducedCompactSubmodule C.ambientPoints Z
local notation "M" => GKModule.StableSubmodule.asGKModule S
local notation "ι₀" => compactLieInducedGenerator K₀ (GK.lieAction (compactCoefficient C V))
local notation "ι₁" => compactLieInducedGenerator K₀ (GKModule.action D₀)
local notation "ι" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (GKModule.action (Q.normalizedLevi Z)) Q.oppositeLeviProjection)

/-- The opposite coefficient restricted to the compact Lie algebra yields
the same compact induction as in the calculation with coactions. -/
def compactOppositeEvaluation :
    compactOpposite C V ≅ (F₀).functor.obj N :=
  (a).induce.mapIso (((b).alongIntersection q).mapIso (negativeEvaluation Q hb Z)) ≪≫
    inductionEvaluation U dQ (Q.compactOppositeParabolicPair_adjoint C.ambientPoints C.leviPoints)
      (Q.compactOppositeParabolicPair_inclusion C.ambientPoints C.leviPoints)
      (Q.compactLieAtLeviGroup_adjoint_differential C.ambientPoints) D₀

theorem compactOppositeEvaluation_generator (v : Z.V) :
    GK.linear (compactOppositeEvaluation C Z).hom (ι₀ v) = ι₁ v :=
  (a).induce_generator (((b).alongIntersection q).map (negativeEvaluation Q hb Z).hom) v

/-- Under compact PBW induction the compact module is identified with the
compact enveloping algebra applied to the original generators. -/
def compactSourceIso : compactOpposite C V ≅ (F₀).functor.obj M :=
  compactOppositeEvaluation C Z ≪≫ (F₀).functor.mapIso
    (Classical.choose (Q.exists_compactOppositeInducedPair_iso C.ambientPoints Z C.leviPoints))

abbrev compactInclusion : M ⟶ (K₂).obj X :=
  GKModule.ofMap (S).inclusion (S).inclusion_intertwines

theorem compactSourceIso_generator (v : Z.V) :
    GK.linear ((compactSourceIso C Z).hom ≫ (F₀).functor.map (compactInclusion C Z))
      (ι₀ v) = ι v := by
  let e := Classical.choose (Q.exists_compactOppositeInducedPair_iso C.ambientPoints Z C.leviPoints)
  have he := Classical.choose_spec (Q.exists_compactOppositeInducedPair_iso C.ambientPoints Z C.leviPoints)
    (1 : UniversalEnvelopingAlgebra ℂ P.k) v
  simp only [one_smul, map_one] at he
  exact (congrArg (fun y : (N).V ↦ (S).inclusion (linearMap e.hom y))
    (compactOppositeEvaluation_generator C Z v)).trans he

/-- Both embeddings in the opposite induction extend the same generators. -/
theorem compactInclusion_evaluation :
    (b).intersectionInductionMap q ((o).oppositeInflation.obj V) ≫
        (b).restrict.map (oppositeEvaluation Q hb Z).hom =
      (compactSourceIso C Z).hom ≫ (F₀).functor.map (compactInclusion C Z) := by
  apply (a).pairInduced_hom_ext (compactCoefficient C V) ((F₀).functor.obj ((K₂).obj X))
  intro v
  exact (congrArg (GK.linear (oppositeEvaluation Q hb Z).hom)
    ((b).intersectionInductionMap_generator q ((o).oppositeInflation.obj V) v)).trans
    ((oppositeEvaluation_generator Q hb Z v).trans (compactSourceIso_generator C Z v).symm)

abbrev compactCoefficientMap :
    M ⟶ (K₂).obj (Q.normalizedCoinductionFunctor.obj Z) :=
  compactInclusion C Z ≫ (K₂).map (Q.normalizedOppositeToCoinduced Z)

set_option backward.isDefEq.respectTransparency false in
theorem compactComparison_evaluation :
    compactComparison C V = (compactSourceIso C Z).hom ≫
      (F₀).functor.map (compactCoefficientMap C Z) ≫
        (b).restrict.map ((normalizedCoinductionIdentity Q hb).hom.app Z) := by
  unfold compactComparison compactCoefficientMap
  rw [comparison_evaluation, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, compactInclusion_evaluation C Z,
    Functor.map_comp, Category.assoc, Category.assoc]
  rfl

end ClassicalFPP.ABPTV
