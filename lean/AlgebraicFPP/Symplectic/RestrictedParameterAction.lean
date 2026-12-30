import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Compatibility of ordinary induction evaluation with restriction of a parabolic. -/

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


theorem restricted_parameter_action
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {h : Type u} [LieRing h] [LieAlgebra ℂ h] (Q : LieSubalgebra ℂ h)
    (i : h →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)) (j : Q →ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ X, (j X).val = i X.val)
    (X : Q) (w : (P.ordinaryMember M N χ Z).V) :
    N.parameterEvaluation P.preservesBracket χ Z
        ((P.ordinaryMember M N χ Z).action (i X.val) w) =
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (j X)
        (N.parameterEvaluation P.preservesBracket χ Z w) := by
  rw [← hj X]
  exact (N.parameterEvaluation_action P.preservesBracket χ Z (j X) w).trans
    (N.parameterFibre_action χ Z (j X) (N.parameterEvaluation P.preservesBracket χ Z w)).symm

end ClassicalFPP.CartanPair
