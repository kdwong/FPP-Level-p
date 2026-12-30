import SharedGK.Modules.Basic

/-! Vanishing along a compact orbit and its tangent directions. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A linear map annihilating the entire compact orbit also annihilates
the infinitesimal compact directions. -/
theorem vanish_compact_tangent (f : Z.V →ₗ[ℂ] V) (z : Z.V)
    (hz : ∀ k, f (Z.compactAction k z) = 0) (D : AlgebraicGroupLieAlgebra ℂ A) :
    f (Z.action (P.inclusion D) z) = 0 := by
  letI := Z.coaction
  have hc : TensorProduct.map f (LinearMap.id : A →ₗ[ℂ] A) (Z.coact z) = 0 := by
    refine tensor_eq_of_separating_functionals
      (fun p : A →ₐ[ℂ] ℂ ↦ p.toLinearMap) R.separates ?_
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    rw [map_zero,LinearMap.tensorComponent_map,LinearMap.comp_id]
    have h := hz k
    rw [← Z.action_coaction,R.action_apply] at h
    exact h
  have h := congrArg (LinearMap.tensorComponent (tangentFunctional A D)) hc
  rw [map_zero,LinearMap.tensorComponent_map,LinearMap.comp_id] at h
  rw [Z.differential]
  exact h

end Representations

end ClassicalFPP
