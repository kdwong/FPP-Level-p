import ClassicalFPP.SectionFourTrivialPrescribedIntermediateRestriction
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateModules
import ClassicalFPP.SectionFourTrivialAssociatedMovingDifferential
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourTrivialPrescribedOriginalParameter
import ClassicalFPP.SectionFourTrivialMovingRelativeTwist
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation
import ClassicalFPP.SectionFourTrivialMovingRestrictionDiagram

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200
set_option maxHeartbeats 1250000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open private prescribedIntermediateEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedIntermediateModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedIntermediateEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


section AmbientTransport

variable {A B g l E : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup E] [Module ℂ E]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]

private def AmbientEvaluationSeparates (X : Representations P)
    (ε : X.V →ₗ[ℂ] E) : Prop :=
  ∀ z, (∀ k : WithConv (A →ₐ[ℂ] ℂ), ε (atPoint k.ofConv X.coaction z) = 0) → z = 0

private theorem transportedParameterEvaluation_separates
    (N : OrdinaryInduction.NormalizedData P Q)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (Z : Representations Q)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hA : AlgebraicPointsSeparate A) (χ : PairCharacter N.parabolicData.parabolicPair)
    {X : Representations P} (hX : X = (N.parameterFunctor χ hP).obj Z) :
    AmbientEvaluationSeparates X (transportAmbientEvaluation hX (N.parameterEvaluation hP χ Z)) := by
  cases hX
  intro z hz
  exact N.parameterEvaluation_separating_compact_translates hP Z hspan
    (K := WithConv (A →ₐ[ℂ] ℂ)) (MonoidHom.id _) (fun u v huv ↦
      hA u v (fun f ↦ huv (WithConv.toConv f))) χ z hz

end AmbientTransport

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

local notation:max "ambientEq" t:arg v:arg =>
  prescribedIntermediateAmbientStandard_eq e d hd he S s href Z bside t v
local notation:max "nativeStd" t:arg v:arg =>
  (((lemma47SplitNormalizedData a).parameterFunctor (χ t v) (P).preservesBracket).obj (D).inducing)

local notation:max "nativeEval" t:arg v:arg =>
  (lemma47SplitNormalizedData a).parameterEvaluation (P).preservesBracket (χ t v) (D).inducing

theorem prescribedIntermediateLocalEvaluation_separates (t : J → ℂ) (v : ℂ) :
    AmbientEvaluationSeparates (T t v)
      (prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v) :=
  show AmbientEvaluationSeparates (((N).parameterFunctor (ξ t v) hL).obj (D).inducing)
      ((N).parameterEvaluation hL (ξ t v) (D).inducing) from
    lemma47SplitWall_parameterEvaluation_separates a c (φ).val (φ).property sep lt (ξ t v) (D).inducing

theorem prescribedIntermediateAmbientEvaluation_separates (t : J → ℂ) (v : ℂ) :
    AmbientEvaluationSeparates (Std t v)
      (prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v) :=
  transportedParameterEvaluation_separates («P» := (P).pairCoordinates)
    (Q := lemma47SplitLeviPair a) (lemma47SplitNormalizedData a)
    (P).preservesBracket (D).inducing (lemma47_original_parabolic_compact_tangent_span n a)
    (compactCoordinateAlgebraicPointsSeparate n) (χ t v) (ambientEq t v)

end ClassicalFPP.SectionFour
