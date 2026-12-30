import ClassicalFPP.SectionFourTrivialPrescribedWallModules
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation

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
local notation "φ" => prescribedWallCompactRefinement e g S s k target
local notation "lt" => prescribedWallGrade_lt e g S s k target
local notation "sep" => prescribedWallFinePointsSeparate e g hg hi S s href Z k target
local notation "N₀" => lemma47SplitWallNormalizedData fineGrading y (φ).val (φ).property sep lt
local notation:max "χ" t:arg v:arg => lemma47AssociatedDeterminantParameters e fineGrading (plateauTrivialLineParameters S t v)
local notation:max "ξ" t:arg v:arg => (χ t v).pullbackAlong (lemma47SplitWallParabolicInclusion fineGrading y)
  (lemma47SplitWallParabolicInclusion_tangent fineGrading y (φ).val (φ).property sep)
  (lemma47SplitWallParabolicInclusion_adjoint fineGrading y (φ).val (φ).property sep)
local notation "hL" => lemma47SplitWallLevi_preservesBracket y

/-- Compact translates of the original inducing evaluation distinguish
vectors in the actual relative standard module. -/
theorem prescribedWall_relativeEvaluation_separates (t : J → ℂ) (v : ℂ) :
    let V := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v
    ∀ u : V.V, (∀ q : WithConv ((B y) →ₐ[ℂ] ℂ),
      prescribedWallRelativeEvaluation e g hg hi S s href Z k target t v
        (atPoint q.ofConv V.coaction u) = 0) → u = 0 := by
  intro V u h
  let D := fineCoefficient
  let ε₀ := prescribedWallNativeEvaluation e g hg hi S s href Z k target t v
  have h₀ (q : WithConv ((B y) →ₐ[ℂ] ℂ)) : ε₀ (atPoint q.ofConv V.coaction u) = 0 := by
    apply D.equiv.symm.injective
    calc
      _ = 0 := h q
      _ = _ := (map_zero D.equiv.symm).symm
  exact lemma47SplitWall_parameterEvaluation_separates
    fineGrading y (φ).val (φ).property sep lt (ξ t v) D.inducing u h₀

end ClassicalFPP.SectionFour
