import SharedGK.Modules.Basic

/-! Differentiation of a compact character on any eigenvector, including in subquotients. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  (X : Representations.{0} P) (v : X.V) (η : GroupLike ℂ A)
  (hv : ∀ k, X.compactAction k v = R.point k (η:A) • v)

include hv in
theorem compact_eigenvector_coaction : X.coact v = v ⊗ₜ[ℂ] (η:A) := by
  apply tensor_eq_of_algebraicPoints R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  rw [LinearMap.tensorComponent_tmul]
  change atPoint (R.point k) X.coaction v = R.point k (η:A) • v
  rw [← R.action_apply,X.action_coaction,hv]

include hv in
theorem compact_eigenvector_differential (D : AlgebraicGroupLieAlgebra ℂ A) :
    X.action (P.inclusion D) v = tangentFunctional A D (η:A) • v := by
  letI := X.coaction
  rw [X.differential]
  change LinearMap.tensorComponent (tangentFunctional A D) (X.coact v) = _
  rw [compact_eigenvector_coaction X v η hv,LinearMap.tensorComponent_tmul]

end ClassicalFPP.ABPTV
