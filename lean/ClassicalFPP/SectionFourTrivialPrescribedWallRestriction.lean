import ClassicalFPP.SectionFourTrivialFixedFibreWallEvaluation
import ClassicalFPP.SectionFourTrivialPrescribedWallModules
import ClassicalFPP.SectionFourTrivialRelativeReciprocity
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation
import ClassicalFPP.SectionFourTrivialActualWallEvaluation
import ClassicalFPP.RationalCompactFactor
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2200
set_option maxHeartbeats 1400000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis n (Fin m) J I e g
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) v)
    (Z : PairModule.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "fineIndex" => Option.some (complementaryFineIndex e g S k target)
local notation "fineGrading" => prescribedComplementaryFlags e g S s fineIndex
local notation "y" => s.descendingWall k
local notation "fineCoefficient" => prescribedFineCoefficient e g hg hi S s href Z fineIndex
local notation:max "fineEval" t:arg v:arg =>
  prescribedComplementaryNativeEvaluation e g hg hi S s href Z t v fineIndex

local notation "φ" => prescribedWallCompactRefinement e g S s k target
local notation "lt" => prescribedWallGrade_lt e g S s k target
local notation "sep" => prescribedWallFinePointsSeparate e g hg hi S s href Z k target
local notation "N₀" => lemma47SplitWallNormalizedData fineGrading y (φ).val (φ).property sep lt
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e fineGrading (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong (lemma47SplitWallParabolicInclusion fineGrading y)
  (lemma47SplitWallParabolicInclusion_tangent fineGrading y (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint fineGrading y (φ).val (φ).property sep)
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

/-- Both adjacent standard modules admit the normalized restriction to
the wall Levi. The restriction keeps the inducing evaluation and removes
the outer half-density from the Lie action. -/
theorem exists_prescribedWallRestriction (t : J → ℂ) (v : ℂ) :
    let U := prescribedComplementaryStandardModule e g hg hi S s href Z t v fineIndex
    let V := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v
    let i := BialgHom.mapDomain (r y)
    ∃ F : Representation.IntertwiningMap ((pointRepresentation U.coaction).comp i)
        (pointRepresentation V.coaction),
      (prescribedWallRelativeEvaluation e g hg hi S s href Z k target t v).comp F.toLinearMap =
        (fineCoefficient).equiv.symm.toLinearMap.comp
          (fineEval t v) ∧
      ∀ (Y : lemma47OriginalSplitLeviLie n y) u,
        F (U.action Y.val u + (lemma47SplitWallOuterHalfDensityInverse y).differential Y • u) =
          V.action Y (F u) := by
  intro U V i
  let D := fineCoefficient
  let E : D.inducing.V ≃ₗ[ℂ] Z.V := D.equiv.symm
  let ε : V.V →ₗ[ℂ] D.inducing.V :=
    prescribedWallNativeEvaluation e g hg hi S s href Z k target t v
  let η : U.V →ₗ[ℂ] D.inducing.V := fineEval t v
  have hχ : ((χ t v).value : B fineGrading) = 1 := rfl
  obtain ⟨F, hF, hlie⟩ := lemma47SplitWall_exists_standardRestriction_pointMap
    fineGrading y (φ).val (φ).property sep lt (χ t v) hχ D.inducing
  refine ⟨F, LinearMap.ext fun u ↦ ?_, hlie⟩
  change E (ε (F u)) = E (η u)
  have heval : ε (F u) = η u := LinearMap.congr_fun hF u
  exact congrArg E heval

/-- The evaluation-preserving restriction to the actual wall Levi. -/
def prescribedWallRestrictionMap (t : J → ℂ) (v : ℂ) :
    let U := prescribedComplementaryStandardModule e g hg hi S s href Z t v fineIndex
    let V := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v
    Representation.IntertwiningMap ((pointRepresentation U.coaction).comp (BialgHom.mapDomain (r y)))
      (pointRepresentation V.coaction) :=
  Classical.choose (exists_prescribedWallRestriction e g hg hi S s href Z k target t v)

theorem prescribedWallRestrictionMap_evaluation (t : J → ℂ) (v : ℂ) :
    (prescribedWallRelativeEvaluation e g hg hi S s href Z k target t v).comp
      (prescribedWallRestrictionMap e g hg hi S s href Z k target t v).toLinearMap =
      (fineCoefficient).equiv.symm.toLinearMap.comp
        (fineEval t v) :=
  (Classical.choose_spec (exists_prescribedWallRestriction e g hg hi S s href Z k target t v)).1

end ClassicalFPP.SectionFour
