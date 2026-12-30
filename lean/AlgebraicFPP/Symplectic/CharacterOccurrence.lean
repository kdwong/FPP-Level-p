import AlgebraicFPP.Symplectic.ParameterOccurrence

/-! Simultaneous occurrence for all trivial compact restrictions. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

variable (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)

def CharacterOccurrence : Prop :=
  ∀ (χ : PairCharacter N.parabolicData.parabolicPair), P.TrivialParameterRestriction M N χ →
    ∀ (Z : Representations.{0} M) (δ : CompactType A₀), P.ParameterOccurs M N χ r Z δ

theorem character_occurrence (he : P.AllParameterEvaluations M N)
    (hr : N.parabolicData.compact.coordinate = r) :
    P.CharacterOccurrence M N r := fun χ hχ ↦ P.parameter_occurs M N χ r hχ he hr

end ClassicalFPP.CartanPair
