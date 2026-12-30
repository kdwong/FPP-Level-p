import ClassicalFPP.SectionFourTrivialPrescribedIntermediateLocalShiftExistence

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def LocalShiftEvaluation
    {B g W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    {X Y : Representations P} (evX : X.V →ₗ[ℂ] W) (evY : Y.V →ₗ[ℂ] W)
    (F : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction)) : Prop :=
  ∀ u : X.V, evY (F u) = evX u

private def IntermediateShiftWitness.pointEquiv
    {B g W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    {X Y : Representations P} {χ : PairCharacter P}
    {evX : X.V →ₗ[ℂ] W} {evY : Y.V →ₗ[ℂ] W}
    (F : IntermediateShiftWitness X Y χ evX evY) :
    (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction) :=
  Representation.Equiv.mk F.linear fun point ↦ LinearMap.ext fun z ↦
    (atPoint_natural (c := X.coaction) (d := Y.coaction) point.ofConv
      F.linear.toLinearMap F.coaction.symm z).symm

private def IntermediateShiftWitness.twistIso
    {B g W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    {X Y : Representations P} {χ : PairCharacter P}
    {evX : X.V →ₗ[ℂ] W} {evY : Y.V →ₗ[ℂ] W}
    (F : IntermediateShiftWitness X Y χ evX evY) : pairCharacterTwist χ X ≅ Y :=
  Representations.isoOfLinearEquiv (X := pairCharacterTwist χ X) (Y := Y) F.linear F.intertwines

private theorem IntermediateShiftWitness.evaluation_pointEquiv
    {B g W : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W] {P : GKCoordinates B g} [P.Presentation]
    {X Y : Representations P} {χ : PairCharacter P}
    {evX : X.V →ₗ[ℂ] W} {evY : Y.V →ₗ[ℂ] W}
    (F : IntermediateShiftWitness X Y χ evX evY) :
    LocalShiftEvaluation evX evY F.pointEquiv :=
  LinearMap.congr_fun F.evaluation

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "P" => originalSymplecticCartanPair n
local notation:max "B" x:arg => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation:max "L" x:arg => lemma47SplitLeviPair x
local notation:max "q" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "c" => trivialLineMovingGrading E

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (Z : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)))

local notation "slen" => (complementaryWallTimes x E).card

variable (bside : Bool)

local notation "idx" => prescribedIntermediateSide e d S bside
local notation "a" => prescribedComplementaryFlags e d S s idx
local notation "D" => prescribedFineCoefficient e d hd he S s href Z idx
local notation "part" => prescribedComplementaryFlags_associated e d S s href idx

local notation "φ" => prescribedIntermediateCompactRefinement e d S s href bside
local notation "sep" => lemma47WallCompactAlgebraicPointsSeparate a
local notation "lt" => prescribedIntermediateSide_refines e d S s href bside
local notation "N" => lemma47SplitWallNormalizedData a c (φ).val (φ).property sep lt
local notation "inc" => lemma47SplitWallParabolicInclusion a c
local notation "hL" => lemma47SplitWallLevi_preservesBracket c
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e a (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong inc
  (lemma47SplitWallParabolicInclusion_tangent a c (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint a c (φ).val (φ).property sep)
local notation:max "Std" t:arg v:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v idx

local notation:max "T" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z bside t v

open private prescribedIntermediateEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedIntermediateModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedIntermediateEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 900000
set_option maxRecDepth 3300
set_option cleanup.letToHave false
private def prescribedIntermediateShiftWitness (t : J → ℂ) (v : ℂ) :=
  HasWallEvaluationPreservingShift.witness a c (φ).val (φ).property sep lt
    (χ t 0) (χ t v) (D).inducing (trivialLineMovingLeviCharacter E v)
    (exists_prescribedIntermediateLocalShift e d hd he S s href Z bside t v)


set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedIntermediateShiftWitness

abbrev prescribedIntermediateLocalShift (t : J → ℂ) (v : ℂ) :
    (pointRepresentation (T t 0).coaction).Equiv (pointRepresentation (T t v).coaction) :=
  (prescribedIntermediateShiftWitness e d hd he S s href Z bside t v).pointEquiv

def prescribedIntermediateLocalTwistIso (t : J → ℂ) (v : ℂ) :
    pairCharacterTwist (trivialLineMovingLeviCharacter E v) (T t 0) ≅ T t v :=
  (prescribedIntermediateShiftWitness e d hd he S s href Z bside t v).twistIso

theorem prescribedIntermediateLocalShift_evaluation (t : J → ℂ) (v : ℂ) :
    LocalShiftEvaluation
      (prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t 0)
      (prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v)
      (prescribedIntermediateLocalShift e d hd he S s href Z bside t v) :=
  (prescribedIntermediateShiftWitness e d hd he S s href Z bside t v).evaluation_pointEquiv


end ClassicalFPP.SectionFour
