import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialPrescribedStageModules

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from ClassicalFPP.SectionFourTrivialPrescribedStageModules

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

include hg hi in
theorem prescribedComplementaryStandardModule_original
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (Z : Representations.{0} (L (originalFlag e g)))
    (t : J → ℂ) (v : ℂ) :
    prescribedComplementaryStandardModule e g hg hi S s href Z t v none =
    ((lemma47SplitNormalizedData (originalFlag e g)).parameterFunctor
      (lemma47SplitDeterminantParameters (originalFlag e g) g (plateauTrivialLineParameters S t v))
      (P).preservesBracket).obj Z := by
  dsimp only [prescribedComplementaryStandardModule, prescribedComplementaryNativeStage,
    prescribedComplementaryFlags, prescribedFineDeterminantGrades, prescribedFineCoefficient, id]

/-- The two endpoint inclusions of the decomposition are the
intermediate and the opposite parabolic of the prescribed fine flag. -/
theorem prescribedComplementaryFlags_endpoints
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S)) :
    prescribedComplementaryFlags e g S s (.some 0) =
      trivialLineIntermediateSplit (originalFlag e g) (movingAxes e S) ∧
    prescribedComplementaryFlags e g S s
      (.some (Fin.last (complementaryWallTimes (originalFlag e g) (movingAxes e S)).card)) =
      -(originalFlag e g) :=
  ⟨s.descendingFlag_zero, s.descendingFlag_last⟩

end ClassicalFPP.SectionFour
