import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourTrivialEvaluatedNormalizedInduction

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Representation WithConv CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} {J : Type} [Fintype J]

local notation "P" => originalSymplecticCartanPair n

private def splitMixedFibre
    (w : Fin n → ℝ) (grades : J → ℝ) (Y : Representations.{0} (lemma47SplitLeviPair w))
    (t : J → ℂ) : Σ S : Representations.{0} (P).pairCoordinates, S.V →ₗ[ℂ] Y.V :=
  evaluatedNormalizedInduction («P» := (P).pairCoordinates) («L» := lemma47SplitLeviPair w)
    (lemma47SplitNormalizedData (n := n) w) (P).preservesBracket
    (lemma47SplitDeterminantParameters (n := n) w grades t) Y

abbrev splitMixedStandard
    (w : Fin n → ℝ) (grades : J → ℝ) (Y : Representations.{0} (lemma47SplitLeviPair w))
    (t : J → ℂ) : Representations.{0} (P).pairCoordinates :=
  (splitMixedFibre w grades Y t).1

abbrev splitMixedEvaluation
    (w : Fin n → ℝ) (grades : J → ℝ) (Y : Representations.{0} (lemma47SplitLeviPair w))
    (t : J → ℂ) : (splitMixedStandard w grades Y t).V →ₗ[ℂ] Y.V :=
  (splitMixedFibre w grades Y t).2

end ClassicalFPP.SectionFour
