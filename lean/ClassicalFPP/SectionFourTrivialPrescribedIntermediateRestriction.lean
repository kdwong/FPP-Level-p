import SharedGK.Modules.Basic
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

section AmbientTransport

variable {A B g l E : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup E] [Module ℂ E]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]

def transportAmbientEvaluation {X X' : Representations P}
    (h : X = X') (ε : X'.V →ₗ[ℂ] E) : X.V →ₗ[ℂ] E :=
  h.symm ▸ ε

private theorem transportAmbientRestriction {X X' : Representations P}
    (h : X = X') (T : Representations Q)
    (i : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ))
    (ε : X'.V →ₗ[ℂ] E) (η : T.V →ₗ[ℂ] E)
    {Extra : Representation.IntertwiningMap
      ((pointRepresentation X'.coaction).comp i) (pointRepresentation T.coaction) → Prop}
    (restriction : ∃ F : Representation.IntertwiningMap
      ((pointRepresentation X'.coaction).comp i) (pointRepresentation T.coaction),
      η.comp F.toLinearMap = ε ∧ Extra F) :
    ∃ F : Representation.IntertwiningMap
      ((pointRepresentation X.coaction).comp i) (pointRepresentation T.coaction),
      η.comp F.toLinearMap = transportAmbientEvaluation h ε := by
  cases h
  exact restriction.imp fun _ h ↦ h.1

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

def prescribedIntermediateAmbientEvaluation (t : J → ℂ) (v : ℂ) :
    (Std t v).V →ₗ[ℂ] (D).inducing.V :=
  transportAmbientEvaluation (ambientEq t v) (nativeEval t v)

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterEvaluation
  OrdinaryInduction.NormalizedData.parameterFunctor
set_option maxHeartbeats 490000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_prescribedIntermediateRestriction (t : J → ℂ) (v : ℂ) :
    ∃ F : Representation.IntertwiningMap
      ((pointRepresentation (Std t v).coaction).comp (BialgHom.mapDomain (r c)))
      (pointRepresentation (T t v).coaction),
      (prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v).comp F.toLinearMap =
        prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v := by
  have hχ : ((χ t v).value : B a) = 1 := rfl
  let hpoint := lemma47SplitWall_exists_standardRestriction_pointMap a c
    (φ).val (φ).property sep lt (χ t v) hχ (D).inducing
  let restricted := (((N).parameterFunctor (ξ t v) (hL)).obj (D).inducing)
  exact transportAmbientRestriction («E» := (D).inducing.V)
    (X := Std t v) (X' := nativeStd t v) (ambientEq t v) restricted (BialgHom.mapDomain (r c))
    (nativeEval t v) ((N).parameterEvaluation (hL) (ξ t v) (D).inducing)
    hpoint

def prescribedIntermediateRestriction (t : J → ℂ) (v : ℂ) :
    Representation.IntertwiningMap ((pointRepresentation (Std t v).coaction).comp (BialgHom.mapDomain (r c)))
      (pointRepresentation (T t v).coaction) :=
  Classical.choose (exists_prescribedIntermediateRestriction e d hd he S s href Z bside t v)

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedIntermediateRestriction
theorem prescribedIntermediateRestriction_evaluation (t : J → ℂ) (v : ℂ) (u : (Std t v).V) :
    prescribedIntermediateLocalEvaluation e d hd he S s href Z bside t v
        (prescribedIntermediateRestriction e d hd he S s href Z bside t v u) =
      prescribedIntermediateAmbientEvaluation e d hd he S s href Z bside t v u :=
  LinearMap.congr_fun (Classical.choose_spec
    (exists_prescribedIntermediateRestriction e d hd he S s href Z bside t v)) u

end ClassicalFPP.SectionFour
