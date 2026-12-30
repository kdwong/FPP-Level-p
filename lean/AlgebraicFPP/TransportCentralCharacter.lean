import SharedGK.Modules.Basic
import AlgebraicFPP.TransportDominantParameter
import AlgebraicFPP.CentralCharacterCoordinates

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [IsKilling ℂ h]

namespace PositiveCartan
variable {C : PositiveCartan g} {J : PositiveCartan h} (t : CartanTransport C.h J.h)
  (hp : t.Positive C.positiveElement J.positiveElement)

namespace ParameterTransport
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The central character of a real parameter in the new Cartan
coordinates acts on the transported representation. -/
theorem hasInfinitesimalCharacter (Λ : C.DominantRealParameter)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (hχ : HasInfinitesimalCharacter d Λ.centralCharacter) :
    HasInfinitesimalCharacter (d.comp t.F.symm.toLieHom) (parameter t hp Λ).centralCharacter :=
  ABPTV.character_in_coordinates t.F (by rw [character t hp Λ]; exact hχ)

end ParameterTransport
end PositiveCartan
end ClassicalFPP
