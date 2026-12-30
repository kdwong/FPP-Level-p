import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedLinearAction
import ClassicalFPP.CompactExteriorHighestFrame

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)


/-- The top exterior power of a subspace preserved by the Borel
supplies a highest weight. Its value is the trace on that subspace. -/
theorem occursOn_of_subspace {P : GKCoordinates B L} [P.Presentation]
    (hs : AlgebraicPointsSeparate B) (T : Representations.{0} P) [Module.Finite ℂ T.V]
    (μ : Module.Dual ℂ h) (S : Submodule ℂ T.V)
    (D : h → Module.End ℂ S) (N : positiveRootSubalgebra h H → Module.End ℂ S)
    (hD : ∀ t s, S.subtype (D t s) = T.action t.val (S.subtype s))
    (hN : ∀ t s, S.subtype (N t s) = T.action t.val (S.subtype s))
    (ht : ∀ t, LinearMap.trace ℂ S (D t) = μ t)
    (hz : ∀ t, LinearMap.trace ℂ S (N t) = 0) :
    OccursOn P.inclusion h H μ := by
  let W := T.exteriorPowerModule hs (Module.finrank ℂ S)
  letI : Module.Finite ℂ W.V :=
    inferInstanceAs (Module.Finite ℂ (⋀[ℂ]^(Module.finrank ℂ S) T.V))
  obtain ⟨v,hv,hw,hn⟩ := Representations.exists_highestFrame_exteriorPower hs T h
    (positiveRootSubalgebra h H) μ S D N hD hN ht hz
  exact occursOn_of_GK h H W μ v hv hw hn

end InvariantDifferentials
end ABPTV
end ClassicalFPP
