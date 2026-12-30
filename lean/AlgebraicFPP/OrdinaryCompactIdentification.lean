import SharedGK.Modules.Basic
import AlgebraicFPP.AffineOrdinaryInduction
import ClassicalFPP.ParameterCompactIdentifications
import ClassicalFPP.OrdinaryCompactFixedFibre

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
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

  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


open TauCeti.Comodule
local notation "A" => ℂ ⊗[ℝ] A₀

variable {ι : Type*}

/-- The compact equivalences of an ordinary family, characterized
by compatibility with the evaluation maps. -/
def CompactIdentification
    (Z : Representations.{u} M) (χ : ι → PairCharacter N.parabolicData.parabolicPair)
    (ν₀ : ι) : Prop :=
    N.CompactAt P.preservesBracket Z χ ν₀

end ClassicalFPP.CartanPair
