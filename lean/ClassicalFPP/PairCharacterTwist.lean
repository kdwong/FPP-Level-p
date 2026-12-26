import SharedGK.TwistEquations
import ClassicalFPP.AlgebraicCohomology

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing
universe v

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates B g} (Z : GKModule.{v} P) (c : GroupLike ℂ B)
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (t : g →ₗ[ℂ] ℂ)
  (ha : ∀ x v, a x v = Z.action x v + t x • v)
  (ht : ∀ x, t.rTensor B (P.adjoint.coact x) = t x ⊗ₜ[ℂ] (1 : B))

/-- A group-like character twists an algebraic joint module and adds its
differential to the infinitesimal action. -/
def twistCharacter (hd : ∀ D, t (P.inclusion D) = tangentFunctional B D (c : B)) : GKModule.{v} P where
  V := Z.V
  action := a
  coaction := letI := Z.coaction; RationalComodule.twist c
  compatible := (PairCoordinates.compatible_iff _ _ _).mpr
    (GKCoordinates.twist_equations Z.action Z.coaction ((P.compatible_iff _ _).mp Z.compatible)
      c a t ha ht hd)

end ClassicalFPP.GKModule
