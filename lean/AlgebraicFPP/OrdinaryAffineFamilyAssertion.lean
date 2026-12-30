import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryCompactIdentification
import AlgebraicFPP.AffineOrdinaryInduction

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 155000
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

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
variable {a : Type u} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)

def HasAffineCompactFamily (Z : Representations.{u} M) (ν z : Module.Dual ℂ a) : Prop :=
  N.AffineAlong P.preservesBracket Z S z (fun t ↦ S.character (ν + t • z))

end ClassicalFPP.CartanPair
