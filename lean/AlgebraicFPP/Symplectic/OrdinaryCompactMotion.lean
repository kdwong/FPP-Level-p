import AlgebraicFPP.Symplectic.ParameterCompactEquiv

/-! Dependence of the compact restriction on a character trivial on
the compact part of the Levi. -/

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

def CompactMotion : Prop :=
  ∀ (χ ψ : PairCharacter N.parabolicData.parabolicPair),
    P.TrivialParameterRestriction M N χ → P.TrivialParameterRestriction M N ψ →
    ∀ Z : Representations.{u} M, P.ParameterCompactEquiv M N χ ψ Z

theorem compact_motion (he : P.AllParameterEvaluations M N) :
    P.CompactMotion M N := fun χ ψ ↦ P.parameter_compact_equiv M N χ ψ he

end ClassicalFPP.CartanPair
