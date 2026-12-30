import SharedGK.Modules.Basic
import AlgebraicFPP.ReductiveInductionData

/-! The intersection of a centralizer with a nonnegative parabolic as an algebraic pair. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ReductiveGrading
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (O : GKCoordinates B g) (S : O.Presentation)
  (H K : g) (hH : O.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
  (hK : O.adjoint.coact K = K ⊗ₜ[ℂ] (1 : B))
local notation "T" => (OrdinaryInduction.SRV.elementCentralizer H ⊓ nonnegativeAdjointSubalgebra K : LieSubalgebra ℂ g)

include S hH hK in
theorem tangent_intersection (D : AlgebraicGroupLieAlgebra ℂ B) : O.inclusion D ∈ (T) :=
  ⟨tangent_centralizes O S H hH D,
    adjointCentralizer_le_nonnegative K (tangent_centralizes O S K hK D)⟩

include S hH hK in
theorem stable_intersection (f : B →ₐ[ℂ] ℂ) (x : g) (hx : x ∈ (T)) :
    atPoint f O.adjoint x ∈ (T) :=
  ⟨stable_levi O S H hH f x hx.1,stable_parabolic O S K hK f x hx.2⟩

def intersectionPair : GKCoordinates B (T) :=
  stablePair O S (T) (tangent_intersection O S H K hH hK)
    (stable_intersection O S H K hH hK)

local notation "J" => intersectionPair O S H K hH hK

theorem intersection_adjoint :
    (T).incl.toLinearMap.rTensor B ∘ₗ (J).adjoint.coact =
      O.adjoint.coact ∘ₗ (T).incl.toLinearMap :=
  stablePair_adjoint O S (T) (tangent_intersection O S H K hH hK)
    (stable_intersection O S H K hH hK)

def intersectionPresentation : (J).Presentation :=
  S.subalgebra (J) rfl (intersection_adjoint O S H K hH hK)

end ReductiveGrading

end ClassicalFPP
