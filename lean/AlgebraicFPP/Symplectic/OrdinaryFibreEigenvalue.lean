import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Evaluation of an induced vector on an element acting by a scalar on the inducing fibre. -/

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


theorem ordinary_evaluation_of_scalar
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    (Y : N.parabolicData.parabolic) (X : ℂ ⊗[ℝ] g₀) (hX : Y.val = X)
    (c : ℂ) (hY : ∀ z : Z.V, Z.action (N.parabolicData.projection Y) z +
      (N.halfDensity.differential Y + χ.differential Y) • z = c • z)
    (w : (P.ordinaryMember M N χ Z).V) :
    N.parameterEvaluation P.preservesBracket χ Z ((P.ordinaryMember M N χ Z).action X w) =
      c • N.parameterEvaluation P.preservesBracket χ Z w := by
  subst X
  exact (N.parameterEvaluation_action P.preservesBracket χ Z Y w).trans (hY _)

end ClassicalFPP.CartanPair
