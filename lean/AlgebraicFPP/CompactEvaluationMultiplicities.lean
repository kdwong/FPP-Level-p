import SharedGK.Modules.Basic

/-! Finite compact multiplicities from a finite-dimensional separating evaluation. -/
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

/-- Evaluation embeds the compact multiplicity space of each type
into the linear maps from that type to the coefficient space. -/
theorem finite_multiplicities_of_evaluation
    [Module.Finite ℂ V] (f : Z.V →ₗ[ℂ] V)
    (hs : ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0) :
    FiniteTypeMultiplicities Z.coaction := by
  apply (R.multiplicities_iff Z.coaction).mp
  rw [Z.action_coaction]
  intro U _ _ _ ρ _ _
  let E : ρ.IntertwiningMap Z.compactAction →ₗ[ℂ] (U →ₗ[ℂ] V) :=
    { toFun := fun i ↦ f.comp i.toLinearMap
      map_add' := fun i j ↦ LinearMap.ext fun u ↦ map_add f (i u) (j u)
      map_smul' := fun c i ↦ LinearMap.ext fun u ↦ map_smul f c (i u) }
  apply Module.Finite.of_injective E
  intro i j hij
  refine DFunLike.ext _ _ fun u ↦ sub_eq_zero.mp (hs _ ?_)
  intro k
  rw [map_sub,← i.isIntertwining,← j.isIntertwining,map_sub,sub_eq_zero]
  exact LinearMap.congr_fun hij (ρ k u)

end Representations

end ClassicalFPP
