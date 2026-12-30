import AlgebraicFPP.Symplectic.SplitAffineCriterion
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter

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

/-- A linear variation of the inducing differential gives an affine Lie action in the common compact realization. -/
theorem splitAffineFamily_of_parameterDifferential
    (w : Fin n → ℝ) {J : Type} [Fintype J] (grades : J → ℝ)
    (Z : Representations.{0} (lemma47SplitLeviPair w))
    (t : J → ℂ) (parameters : ℂ → J → ℂ) (h₀ : parameters 0 = t)
    (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ ((P).inclusion D) = 0)
    (hdiff : ∀ v (X : lemma47OriginalSplitParabolicLie n w),
      (lemma47SplitDeterminantParameters w grades (parameters v)).differential X -
        (lemma47SplitDeterminantParameters w grades t).differential X = v * ζ X.val) :
    HasAffineNormalizedFamily («P» := (P).pairCoordinates) («L» := lemma47SplitLeviPair w)
      (lemma47SplitNormalizedData w) (P).preservesBracket Z
      (fun v ↦ lemma47SplitDeterminantParameters w grades (parameters v))
      (lemma47SplitDeterminantParameters w grades t) ζ :=
  splitAffine_of_character w (E := J → ℂ) Z (lemma47SplitDeterminantParameters w grades)
    (lemma47SplitDeterminantParameters_value w grades) t parameters h₀ ζ hζ hdiff

end ClassicalFPP.SectionFour
