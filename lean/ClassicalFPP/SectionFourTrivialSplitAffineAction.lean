import ClassicalFPP.SectionFourTrivialFixedFibreAffineAction
import ClassicalFPP.SectionFourLemma47Reciprocity
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter

noncomputable section

set_option quotPrecheck false

open WithConv Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (PairCharacter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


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
    (Z : GKModule.{0} (lemma47SplitLeviPair w))
    (t : J → ℂ) (parameters : ℂ → J → ℂ) (h₀ : parameters 0 = t)
    (ζ : Module.Dual ℂ g)
    (hζ : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ζ ((P).inclusion D) = 0)
    (hdiff : ∀ v (X : lemma47OriginalSplitParabolicLie n w),
      (lemma47SplitDeterminantParameters w grades (parameters v)).differential X -
        (lemma47SplitDeterminantParameters w grades t).differential X = v * ζ X.val) :
    let N := lemma47SplitNormalizedData (n := n) w
    let χ := lemma47SplitDeterminantParameters (n := n) w grades
    HasAffineNormalizedFamily («P» := (P).pairCoordinates) («L» := lemma47SplitLeviPair w)
      N (P).preservesBracket Z (fun v ↦ χ (parameters v)) (χ t) ζ := by
  let N' := lemma47SplitNormalizedData (n := n) w
  let χ' := lemma47SplitDeterminantParameters (n := n) w grades
  exact affineAction_of_fixedCompactFibre («P» := (P).pairCoordinates) («L» := lemma47SplitLeviPair w)
    N' (P).preservesBracket Z (fun v ↦ χ' (parameters v)) (χ' t)
    (congrArg χ' h₀) (by rfl) (fun _ ↦ by rfl)
    (fun _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective w (χ' t) Z c)
    (fun v _ _ _ c ↦ lemma47SplitParameterEvaluation_bijective w (χ' (parameters v)) Z c)
    (lemma47_original_parabolic_compact_tangent_span n w)
    (compactCoordinateAlgebraicPointsSeparate n) ζ hζ hdiff

end ClassicalFPP.SectionFour
