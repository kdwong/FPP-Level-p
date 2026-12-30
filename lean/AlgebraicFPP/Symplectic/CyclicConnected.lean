import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CyclicGK
import ClassicalFPP.RationalConnectedIntertwiners

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open RationalComodule
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (P : GKCoordinates B g)
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)
  (hd : EnvelopingCoaction.PreservesBracket P.adjoint)
  (had : letI := P.adjoint; ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ x : g,
    coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

include hB hconn hd had in
/-- For a connected compact group the algebraic character of the
generating line determines a rational compact action on the cyclic space. -/
theorem exists_compatible (χ : GroupLike ℂ B)
    (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      r (P.inclusion D) v = tangentFunctional B D (χ : B) • v) :
    ∃ c : TauCeti.Comodule ℂ B (LinearMap.range (orbit r v)),
      P.Equations c (action r v) := by
  let _ := twistedAdjoint P.adjoint hd χ
  let T := lieStableSubcomoduleOfConnected hB hconn (LinearMap.ker (orbit r v))
    (orbit_kernel r v P.adjoint hd P.inclusion χ had hv)
  obtain ⟨c,hc⟩ := compact_action r v P.adjoint hd P.inclusion χ had hv T rfl
  let W := LinearMap.range (orbit r v)
  let _ := P.adjoint
  let _ := c
  let _ := tensor ℂ B g W
  refine ⟨c,fun D ↦ hc D, ⟨TensorProduct.lift (action r v).toLinearMap, ?_⟩, rfl⟩
  exact colinear_of_lieIntertwining_of_connected hB hconn _
    (infinitesimal_covariance (action r v) P c had hc)

end ClassicalFPP.CyclicSpace
