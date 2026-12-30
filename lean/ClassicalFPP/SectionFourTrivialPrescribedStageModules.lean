import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialPrescribedStageCoefficients

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation:max "w" a:arg i:arg =>
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation:max "originalFlag" frame:arg grades:arg =>
  (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades)
local notation:max "movingAxes" frame:arg lines:arg =>
  (Finset.map (plateauTrivialLineAxis frame) lines)
local notation:max "stageIndex" frame:arg grades:arg lines:arg =>
  (Option (Fin ((complementaryWallTimes (originalFlag frame grades) (movingAxes frame lines)).card + 1)))
local notation:max "Refines" frame:arg grades:arg lines:arg =>
  (∀ a₁ a₂ : Ax,
    w (trivialLineMovingGrading (movingAxes frame lines)) a₁ <
      w (trivialLineMovingGrading (movingAxes frame lines)) a₂ →
        w (originalFlag frame grades) a₁ < w (originalFlag frame grades) a₂)

/-- The original determinant grades in the original chamber and the signed grades on a fine stage. -/
def prescribedFineDeterminantGrades
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S)) :
    stageIndex e g S → J → ℝ
  | none => g
  | some stage => lemma47AssociatedDeterminantGrades e (s.descendingFlag stage)

include hg hi in
private def prescribedComplementaryNativeStage
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (Z : Representations.{0} (L (originalFlag e g)))
    (t : J → ℂ) (v : ℂ) (p : stageIndex e g S) :
    Σ X : Representations.{0} (P).pairCoordinates,
      X.V →ₗ[ℂ] (prescribedFineCoefficient e g hg hi S s href Z p).inducing.V :=
  let y := prescribedComplementaryFlags e g S s p
  let t' := plateauTrivialLineParameters S t v
  let V := (prescribedFineCoefficient e g hg hi S s href Z p).inducing
  let χ := lemma47SplitDeterminantParameters y (prescribedFineDeterminantGrades e g S s p) t'
  let N := lemma47SplitNormalizedData y
  ⟨(N.parameterFunctor χ (P).preservesBracket).obj V,
    N.parameterEvaluation (P).preservesBracket χ V⟩

include hg hi in
/-- The determinant characters on the original axes give the varying
standard modules on the actual prescribed flags. -/
def prescribedComplementaryStandardModule
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (Z : Representations.{0} (L (originalFlag e g)))
    (t : J → ℂ) (v : ℂ) (p : stageIndex e g S) : Representations.{0} (P).pairCoordinates :=
  (prescribedComplementaryNativeStage e g hg hi S s href Z t v p).1

include hg hi in
/-- The inducing evaluation with codomain in the indicated stage's
inducing coefficient. -/
def prescribedComplementaryNativeEvaluation
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (Z : Representations.{0} (L (originalFlag e g)))
    (t : J → ℂ) (v : ℂ) (p : stageIndex e g S) :
    (prescribedComplementaryStandardModule e g hg hi S s href Z t v p).V →ₗ[ℂ]
      (prescribedFineCoefficient e g hg hi S s href Z p).inducing.V :=
  (prescribedComplementaryNativeStage e g hg hi S s href Z t v p).2

end ClassicalFPP.SectionFour
