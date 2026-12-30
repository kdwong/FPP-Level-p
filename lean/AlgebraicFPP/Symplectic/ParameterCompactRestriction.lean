import AlgebraicFPP.Symplectic.CharacterMultiplicities

/-! Specialization to parameters which are trivial on the compact Levi. -/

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

variable (χ : PairCharacter N.parabolicData.parabolicPair)

/-- Triviality on the compact Levi for a character of the parabolic. -/
def TrivialParameterRestriction : Prop := (χ.value : B) = 1

/-- Multiplication by a character trivial on the compact Levi preserves
the compact restriction formula for every coefficient. -/
theorem multiplicities_at_parameter (hm : P.CharacterMultiplicities M N)
    (hχ : P.TrivialParameterRestriction M N χ) :
    ∀ Z : Representations.{u} M, P.AllCompactMultiplicities M N χ Z :=
  fun Z ↦ hm χ Z hχ

end ClassicalFPP.CartanPair
