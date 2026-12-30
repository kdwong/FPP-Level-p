import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.OrdinaryInductionEvaluation

/-! The difference of the evaluated actions along an affine character, on a fixed compact type. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


theorem ordinary_evaluation_motion
    (χ₁ χ₂ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    (c : ℂ) (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g₀))
    (hpar : ∀ Y : N.parabolicData.parabolic, χ₂.differential Y - χ₁.differential Y = c * ζ Y.val)
    (hζ : ∀ D, ζ (P.pairCoordinates.inclusion D) = 0)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    {U : Type u} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U]
    (j₁ : letI := (P.ordinaryMember M N χ₁ Z).coaction
          Hom ℂ (ℂ ⊗[ℝ] A₀) U (P.ordinaryMember M N χ₁ Z).V)
    (j₂ : letI := (P.ordinaryMember M N χ₂ Z).coaction
          Hom ℂ (ℂ ⊗[ℝ] A₀) U (P.ordinaryMember M N χ₂ Z).V)
    (he : ∀ u : U, N.parameterEvaluation P.preservesBracket χ₁ Z (j₁ u) =
      N.parameterEvaluation P.preservesBracket χ₂ Z (j₂ u))
    (X : ℂ ⊗[ℝ] g₀) (u : U) :
    N.parameterEvaluation P.preservesBracket χ₂ Z ((P.ordinaryMember M N χ₂ Z).action X (j₂ u)) -
      N.parameterEvaluation P.preservesBracket χ₁ Z ((P.ordinaryMember M N χ₁ Z).action X (j₁ u)) =
        (c * ζ X) • N.parameterEvaluation P.preservesBracket χ₁ Z (j₁ u) := by
  exact N.parameterEvaluation_action_sub_of_matched_compact_maps P.preservesBracket Z
    (χ₁ := χ₁) (χ₂ := χ₂) j₁ j₂ he (c • ζ) hpar
    (fun T ↦ (congrArg (fun z : ℂ ↦ c * z) (hζ T)).trans (mul_zero _))
    (by rw [show P.pairCoordinates.inclusion.range = P.k from P.range_eq_fixed]
        exact hspan) X u

end ClassicalFPP.CartanPair
