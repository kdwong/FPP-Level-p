import AlgebraicFPP.Symplectic.AffineParameterCriterion
import ClassicalFPP.SectionFourLemma47Reciprocity

noncomputable section

set_option quotPrecheck false

open WithConv Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true


open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance affineRealKilling (n : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance affineComplexKilling (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀


variable (w : Fin n → ℝ)
local notation "N" => lemma47SplitNormalizedData w
local notation "L" => lemma47SplitLeviPair w

/-- The compact reciprocity isomorphism for the split parabolic is
independent of the choice of the characters varying on its Levi factor. -/
theorem splitAffine_of_character {E : Type}
    (Z : Representations.{0} L)
    (χ : E → PairCharacter (N).parabolicData.parabolicPair)
    (hv : ∀ t, (χ t).value = 1)
    (t : E) (parameters : ℂ → E) (h₀ : parameters 0 = t)
    (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ ((P).inclusion D) = 0)
    (hdiff : ∀ v (X : (N).parabolicData.parabolic),
      (χ (parameters v)).differential X - (χ t).differential X = v * ζ X.val) :
    HasAffineNormalizedFamily («P» := (P).pairCoordinates) («L» := L)
      (N) (P).preservesBracket Z (fun v ↦ χ (parameters v)) (χ t) ζ := by
  refine affineAction_of_reciprocity («P» := (P).pairCoordinates) («L» := L)
    (N) (P).preservesBracket Z χ hv ?_ ?_ (compactCoordinateAlgebraicPointsSeparate n)
    t parameters h₀ ζ hζ hdiff
  · intro μ V _ _ c
    exact lemma47SplitParameterEvaluation_bijective w μ Z c
  · exact lemma47_original_parabolic_compact_tangent_span n w

end ClassicalFPP.SectionFour
