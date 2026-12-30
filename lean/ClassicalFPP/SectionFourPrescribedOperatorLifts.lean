import ClassicalFPP.SectionFourWallInduction
import ClassicalFPP.SectionFourTrivialPrescribedWallRestriction

/-! The wall restrictions of Proposition 4.10 are induced by the
isomorphisms of normalized induction in stages. -/

open CategoryTheory
noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 2200
set_option maxHeartbeats 110000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

section Walls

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
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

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


set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation prescribedWallRestrictionMap

/-- The restriction to either side of a wall is the outer inducing evaluation. -/
theorem prescribedWallRestriction_isStage (t : J → ℂ) (v : ℂ) :
    IsStageRestriction (lemma47SplitNormalizedData y) (P).preservesBracket
      (zeroPrincipalStageParameter y (fun _ ↦ 0))
      (X := prescribedComplementaryStandardModule e g hg hi S s href Z t v fineIndex)
      (U := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v)
      (prescribedWallRestrictionMap e g hg hi S s href Z k target t v).toLinearMap := by
  have he (u : (prescribedComplementaryStandardModule e g hg hi S s href Z t v fineIndex).V) :
      prescribedWallNativeEvaluation e g hg hi S s href Z k target t v
        (prescribedWallRestrictionMap e g hg hi S s href Z k target t v u) =
        fineEval t v u :=
    (fineCoefficient).equiv.symm.injective (LinearMap.congr_fun
      (prescribedWallRestrictionMap_evaluation e g hg hi S s href Z k target t v) u)
  exact splitWall_isStageRestriction fineGrading y lt (φ).val (φ).property sep
    (χ t v) rfl (fineCoefficient).inducing
    (X := prescribedComplementaryStandardModule e g hg hi S s href Z t v fineIndex) rfl
    (prescribedWallRestrictionMap e g hg hi S s href Z k target t v) he

end Walls

end ClassicalFPP.SectionFour
