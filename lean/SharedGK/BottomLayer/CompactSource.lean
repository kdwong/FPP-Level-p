import SharedGK.Modules.Basic
import SharedGK.Comparison.ComparisonEvaluation
import SharedGK.BottomLayer.DirectBottomLayer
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

set_option quotPrecheck false
local notation "hb" => C.levi_isLinearlyReductive
local notation "q" => oppositeStable Q hb
local notation "o" => opposed Q hb

local notation "b" => compactAtLevi C

open Representations

local notation "Q₀" => Q.compactLieAtLeviGroup C.ambientPoints
local notation "U" => compactAtLeviPresentation C
local notation "dQ" => Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints
local notation "iQ" => Q.compactLieAtLeviGroup_inclusion C.ambientPoints
local notation "aQ" => Q.compactLieAtLeviGroup_adjoint C.ambientPoints
local notation "K₂" => restrictLieFunctor P.k.incl iQ aQ
local notation "χ" => lieRestrictionIso (G := Q.ambientPair) Q₀ iQ aQ

local notation "a" => HarishChandraPair.Stable.intersection b q
local notation "K₀" => Q.oppositeParabolic.comap P.k.incl
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 48000
set_option Elab.async false
set_option maxRecDepth 5000

variable [P.pairCoordinates.Presentation]
variable (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair)

private abbrev compactLeviInput (W : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    Representations.{0} Q.leviPair := W

private abbrev negativeOnIntersection (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (a).pair :=
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  Q.compactOppositeCoefficient C.ambientPoints (compactLeviInput C Z) C.leviPoints

private abbrev compactOppositeModel (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (b).pair :=
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  Q.compactOppositeInducedPair C.ambientPoints (compactLeviInput C Z) C.leviPoints

private abbrev compactSpan (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : GK.{0} (b).pair :=
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  Representations.StableSubmodule.asGK
    (Q.oppositeInducedCompactSubmodule C.ambientPoints (compactLeviInput C Z))

local notation "V" => Z
local notation "X" => Q.oppositeInducedPair (Q.normalizedLevi (compactLeviInput C Z))
local notation "N" => compactOppositeModel C Z
local notation "D₀" => negativeOnIntersection C Z
local notation "S" => Q.oppositeInducedCompactSubmodule C.ambientPoints (compactLeviInput C Z)
local notation "M" => compactSpan C Z
local notation "ι₀" => compactLieInducedGenerator K₀ (GK.lieAction (compactCoefficient C V))
local notation "ι₁" => compactLieInducedGenerator K₀ (GK.lieAction D₀)
local notation "ι" => compactLieInducedGenerator Q.oppositeParabolic
  (Q.normalizedOppositeAction Z)

set_option maxHeartbeats 380000 in
/-- Restriction of the negative parabolic coefficient on the same vector space. -/
def compactNegativeIso :
    compactCoefficient C Z ≅ D₀ := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  refine ((b).alongIntersection q).mapIso (negativeEvaluation Q hb Z) ≪≫ ?_
  refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ?_ (fun _ _ ↦ rfl)
  intro k v
  exact (LinearMap.congr_fun (DFunLike.congr_fun (Representations.action_coaction
    (P := Q.oppositePair) (Q.inflateOpposite (Q.normalizedLevi (compactLeviInput C Z)))) k) v).symm

/-- The compact induction obtained by restriction of the opposite coefficient. -/
def compactOppositeEvaluation :
    compactOpposite C Z ≅ N := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact (a).induce.mapIso (compactNegativeIso C Z) ≪≫
    inductionEvaluation U dQ (Q.compactOppositeParabolicPair_adjoint C.ambientPoints C.leviPoints)
      (Q.compactOppositeParabolicPair_inclusion C.ambientPoints C.leviPoints)
      (Q.compactLieAtLeviGroup_adjoint_differential C.ambientPoints) D₀

set_option maxHeartbeats 350000 in
theorem compactOppositeEvaluation_generator (v : Z.V) :
    GK.linear (compactOppositeEvaluation C Z).hom (ι₀ v) = ι₁ v := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact (a).induce_generator (compactNegativeIso C Z).hom v

/-- The compact module is the span of the compact enveloping algebra
applied to the original generators. -/
def compactSourceIso :
    compactOpposite C Z ≅ M := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact compactOppositeEvaluation C Z ≪≫
    Classical.choose (Q.exists_compactOppositeInducedPair_iso C.ambientPoints (compactLeviInput C Z) C.leviPoints)

abbrev compactInclusion :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    M ⟶ (K₂).obj X := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact Representations.ofMap («X» := M) (Y := (K₂).obj X) (S).inclusion (S).inclusion_intertwines

set_option maxHeartbeats 350000 in
theorem compactSourceIso_generator (v : Z.V) :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    GK.linear ((compactSourceIso C Z).hom ≫ compactInclusion C Z) (ι₀ v) = ι v := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  let e := Classical.choose (Q.exists_compactOppositeInducedPair_iso C.ambientPoints (compactLeviInput C Z) C.leviPoints)
  have he := Classical.choose_spec (Q.exists_compactOppositeInducedPair_iso C.ambientPoints (compactLeviInput C Z) C.leviPoints)
    (1 : UniversalEnvelopingAlgebra ℂ P.k) v
  simp only [one_smul, map_one] at he
  exact (congrArg (fun y : (N).V ↦ (S).inclusion (GK.linear e.hom y))
    (compactOppositeEvaluation_generator C Z v)).trans he

/-- Both embeddings in the opposite induction extend the same generators. -/
theorem compactInclusion_evaluation :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    (b).intersectionInductionMap q ((o).oppositeInflation.obj V) ≫
        (b).restrict.map (oppositeEvaluation Q hb Z).hom =
      (compactSourceIso C Z).hom ≫ compactInclusion C Z ≫ (χ).hom.app X := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  apply (a).pairInduced_hom_ext (compactCoefficient C V) ((b).restrict.obj X)
  intro v
  exact (congrArg (GK.linear (oppositeEvaluation Q hb Z).hom)
    ((b).intersectionInductionMap_generator q ((o).oppositeInflation.obj V) v)).trans
    ((oppositeEvaluation_generator Q hb Z v).trans (compactSourceIso_generator C Z v).symm)

abbrev compactCoefficientMap :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    M ⟶ (K₂).obj (Q.normalizedCoinductionFunctor.obj Z) := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact compactInclusion C Z ≫ (K₂).map (Q.normalizedOppositeToCoinduced Z)

set_option backward.isDefEq.respectTransparency false in
theorem compactComparison_evaluation :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    compactComparison C V = (compactSourceIso C Z).hom ≫
      compactCoefficientMap C Z ≫ (χ).hom.app (Q.normalizedCoinductionFunctor.obj Z) ≫
        (b).restrict.map ((normalizedCoinductionIdentity Q hb).hom.app Z) := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  unfold compactComparison compactCoefficientMap
  rw [comparison_evaluation, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, compactInclusion_evaluation C Z]
  simp only [Category.assoc, NatTrans.naturality_assoc] <;> rfl

end ClassicalFPP.ABPTV
