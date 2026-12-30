import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalTwist
import SharedGK.Modules.Basic

/-! Recovery of a rational compact character from its differential. -/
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

/-- For a connected compact group, a prescribed rational character is
determined on a vector by its differential. -/
theorem eigenvector_of_compact_differential
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    (η : GroupLike ℂ A) (v : Z.V)
    (hv : ∀ D, Z.action (P.inclusion D) v = tangentFunctional A D (η:A) • v) (k : R.K) :
    Z.compactAction k v = R.point k (η:A) • v := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
  let c := RationalComodule.twist (V := ℂ) η
  have hη (a : ℂ) : c.coact a = a ⊗ₜ[ℂ] (η:A) := by
    change RationalComodule.shift ℂ (η:A) (a ⊗ₜ[ℂ] (1 : A)) = _
    rw [RationalComodule.shift,LinearMap.lTensor_tmul]
    simp
  letI : TauCeti.Comodule ℂ A ℂ := c
  letI := Z.coaction
  let f := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  have h : f.rTensor A ∘ₗ c.coact = Z.coact ∘ₗ f := by
    apply colinear_of_lieIntertwining_of_connected R.separates hc
    intro D a
    change f (LinearMap.tensorComponent (tangentFunctional A D) (c.coact a)) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) (f a)
    rw [hη,LinearMap.tensorComponent_tmul,← Z.differential,map_smul]
    change _ • (a • v) = Z.action (P.inclusion D) (a • v)
    rw [map_smul,hv,smul_comm]
  have he := (R.colinear_iff c Z.coaction f).mp h k 1
  rw [Z.action_coaction,R.action_apply] at he
  change LinearMap.tensorComponent (R.point k).toLinearMap (c.coact 1) • v =
    Z.compactAction k ((1 : ℂ) • v) at he
  rw [hη,LinearMap.tensorComponent_tmul,smul_eq_mul,mul_one,one_smul] at he
  exact he.symm

end Representations

end ClassicalFPP
