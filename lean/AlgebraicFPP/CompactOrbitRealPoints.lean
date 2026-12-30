import AlgebraicFPP.CompactOrbitDifferential

/-! Restriction of a separating compact orbit to a dense real group. -/
noncomputable section
open WithConv Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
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

/-- A separating family of compact points suffices for testing
vanishing of a vector-valued coefficient on an orbit. -/
theorem evaluation_separate_of_points (f : Z.V →ₗ[ℂ] V)
    (hf : ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0)
    {K : Type} (p : K → WithConv (A →ₐ[ℂ] ℂ))
    (hp : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (v : Z.V) (hv : ∀ k, f (atPoint (p k).ofConv Z.coaction v) = 0) : v = 0 := by
  letI := Z.coaction
  have hc : TensorProduct.map f (LinearMap.id : A →ₗ[ℂ] A) (Z.coact v) = 0 := by
    refine tensor_eq_of_separating_functionals (fun k ↦ (p k).ofConv.toLinearMap) hp ?_
    intro k
    rw [map_zero,LinearMap.tensorComponent_map,LinearMap.comp_id]
    exact hv k
  have hu (x : A →ₐ[ℂ] ℂ) : f (atPoint x Z.coaction v) = 0 := by
    have h := congrArg (LinearMap.tensorComponent x.toLinearMap) hc
    rw [map_zero,LinearMap.tensorComponent_map,LinearMap.comp_id] at h
    exact h
  refine hf v fun k ↦ ?_
  rw [← Z.action_coaction,R.action_apply]
  exact hu _

end Representations

end ClassicalFPP
