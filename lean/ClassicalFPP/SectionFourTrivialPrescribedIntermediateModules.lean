import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialEvaluatedNormalizedInduction
import ClassicalFPP.SectionFourTrivialPrescribedIntermediateRefinement
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionFourTrivialPrescribedOriginalParameter
import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SectionFourTrivialWallPointSeparation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 170000
set_option diagnostics true

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from ClassicalFPP.SectionFourTrivialPrescribedStageModules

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

private def prescribedIntermediateEvaluatedStandard (t : J → ℂ) (v : ℂ) :
    Σ M : Representations.{0} (L c), M.V →ₗ[ℂ] (D).inducing.V :=
  evaluatedNormalizedInduction («P» := L c) («L» := L a)
    (N) hL (ξ t v) (D).inducing

/-- The restriction of either prescribed standard module to its
parabolic in the moving Levi, with its relative normalization. -/
abbrev prescribedIntermediateLocalStandard (t : J → ℂ) (v : ℂ) : Representations.{0} (L c) :=
  (prescribedIntermediateEvaluatedStandard e d hd he S s href Z bside t v).1

local notation:max "T" t:arg v:arg => prescribedIntermediateLocalStandard e d hd he S s href Z bside t v

abbrev prescribedIntermediateLocalEvaluation (t : J → ℂ) (v : ℂ) :
    (T t v).V →ₗ[ℂ] (D).inducing.V :=
  (prescribedIntermediateEvaluatedStandard e d hd he S s href Z bside t v).2

include s in
private theorem intermediateAmbientParameter_eq (t : J → ℂ) (v : ℂ) :
    lemma47SplitDeterminantParameters a (prescribedFineDeterminantGrades e d S s idx)
      (plateauTrivialLineParameters S t v) = χ t v := by
  cases bside
  · exact (lemma47AssociatedDeterminantParameters_original e d
      (plateauTrivialLineParameters S t v)).symm
  · rfl

private theorem prescribedStandard_explicit (t : J → ℂ) (v : ℂ)
    (i : Option (Fin (slen + 1))) :
    prescribedComplementaryStandardModule e d hd he S s href Z t v i =
      ((lemma47SplitNormalizedData (prescribedComplementaryFlags e d S s i)).parameterFunctor
        (lemma47SplitDeterminantParameters (prescribedComplementaryFlags e d S s i)
          (prescribedFineDeterminantGrades e d S s i) (plateauTrivialLineParameters S t v))
        (P).preservesBracket).obj (prescribedFineCoefficient e d hd he S s href Z i).inducing := by
  dsimp only [prescribedComplementaryStandardModule, prescribedComplementaryNativeStage]

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor

set_option maxHeartbeats 90000 in
theorem prescribedIntermediateAmbientStandard_eq (t : J → ℂ) (v : ℂ) :
    Std t v = ((lemma47SplitNormalizedData a).parameterFunctor (χ t v) (P).preservesBracket).obj (D).inducing := by
  let M := lemma47SplitNormalizedData a
  let Zₐ := (D).inducing
  let F := fun (character : PairCharacter M.parabolicData.parabolicPair) ↦
    (M.parameterFunctor character (P).preservesBracket).obj Zₐ
  have heq := intermediateAmbientParameter_eq e d S s bside t v
  let h₀ := prescribedStandard_explicit e d hd he S s href Z t v idx
  let hF := congrArg F heq
  exact h₀.trans hF

end ClassicalFPP.SectionFour
