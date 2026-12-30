import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation
import ClassicalFPP.SectionFourTrivialRelativeCompactSpan
import ClassicalFPP.SectionFourTrivialWallPointSeparation
import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.SectionFourCompactMatrixCovariance

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv Representation
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

section Separation

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

private def InducingEvaluationSeparates : Prop :=
  let S := (N.parameterFunctor χ hP).obj Z
  ∀ v : S.V, (∀ a : WithConv (A →ₐ[ℂ] ℂ),
    N.parameterEvaluation hP χ Z (atPoint a.ofConv S.coaction v) = 0) → v = 0

private theorem inducingEvaluationSeparates_of_compact_span
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    InducingEvaluationSeparates N hP χ Z :=
  N.parameterEvaluation_orbit_separating hP Z χ hA hspan

end Separation

variable {n : ℕ} (x y : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation:max "A" a:arg => lemma47SplitAmbientPair a

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction x)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (hxy : ∀ a b : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y b →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x b)

local notation "N" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

local notation "hL" => lemma47SplitWallLevi_preservesBracket y

include hφ hBx hxy in
/-- The translates of the original inducing evaluation separate the
relative standard module under its algebraic compact group. -/
theorem lemma47SplitWall_parameterEvaluation_separates
    (χ : PairCharacter (lemma47SplitWallNormalizedData x y φ hφ hBx hxy).parabolicData.parabolicPair)
    (Z : Representations.{0} (lemma47SplitLeviPair x)) :
    InducingEvaluationSeparates («P» := lemma47SplitLeviPair y) («L» := lemma47SplitLeviPair x)
      (lemma47SplitWallNormalizedData x y φ hφ hBx hxy) (lemma47SplitWallLevi_preservesBracket y) χ Z :=
  inducingEvaluationSeparates_of_compact_span («P» := lemma47SplitLeviPair y)
    («L» := lemma47SplitLeviPair x) (lemma47SplitWallNormalizedData x y φ hφ hBx hxy)
    (lemma47SplitWallLevi_preservesBracket y) χ Z (lemma47WallCompactAlgebraicPointsSeparate y)
    (lemma47Split_relative_compact_span x y)

end ClassicalFPP.SectionFour
