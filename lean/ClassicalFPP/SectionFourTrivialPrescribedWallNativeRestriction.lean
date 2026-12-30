import ClassicalFPP.SectionFourTrivialPrescribedWallRestriction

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
set_option maxHeartbeats 500000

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
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "fineIndex" => Option.some (complementaryFineIndex e g S k target)
local notation "fineGrading" => prescribedComplementaryFlags e g S s fineIndex
local notation "y" => s.descendingWall k
local notation "fineCoefficient" => prescribedFineCoefficient e g hg hi S s href Z fineIndex
local notation:max "fineEval" t:arg v:arg =>
  prescribedComplementaryNativeEvaluation e g hg hi S s href Z t v fineIndex

private abbrev nativeWallEvaluationLaws {U V W T : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (e : W ≃ₗ[ℂ] T) (f : V →ₗ[ℂ] W) {i : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W}
    {j : V →ₗ[ℂ] T} (_h : j.comp i = e.toLinearMap.comp g)
    : Prop := j = e.toLinearMap.comp f ∧ f.comp i = g

private theorem cancel_evaluation_transport {U V W T : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (e : W ≃ₗ[ℂ] T) (f : V →ₗ[ℂ] W) {i : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W}
    {j : V →ₗ[ℂ] T} (h : j.comp i = e.toLinearMap.comp g)
    (hj : j = e.toLinearMap.comp f) : j = e.toLinearMap.comp f ∧ f.comp i = g := by
  refine ⟨hj, ?_⟩
  subst j
  exact LinearMap.ext fun z ↦ e.injective (LinearMap.congr_fun h z)

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap

/-- Restriction preserves the inducing evaluation before and after
transport to the original coefficient. -/
theorem prescribedWallRestrictionMap_nativeEvaluation (t : J → ℂ) (v : ℂ) :
    nativeWallEvaluationLaws (fineCoefficient).equiv.symm
      (prescribedWallNativeEvaluation e g hg hi S s href Z k target t v)
      (prescribedWallRestrictionMap_evaluation e g hg hi S s href Z k target t v) :=
  cancel_evaluation_transport (fineCoefficient).equiv.symm
    (prescribedWallNativeEvaluation e g hg hi S s href Z k target t v)
    (prescribedWallRestrictionMap_evaluation e g hg hi S s href Z k target t v) rfl

end ClassicalFPP.SectionFour
