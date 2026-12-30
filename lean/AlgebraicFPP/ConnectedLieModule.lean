import SharedGK.Modules.Basic
import ClassicalFPP.RationalConnectedIntertwiners

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open ABPTV

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- For a connected compact group, the prescribed infinitesimal action
already implies equivariance of the full Lie action. This criterion
also applies to infinite-dimensional rational representations. -/
theorem compatible_of_connected {B g V : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] (P : GKCoordinates B g) [R : P.Presentation]
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (c : TauCeti.Comodule ℂ B V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : letI := c; ∀ D, σ (P.inclusion D) = coactComponent (tangentFunctional B D)) :
    P.Compatible c σ := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := P.adjoint
  letI := c
  letI := tensor ℂ B g V
  let f := TensorProduct.lift σ.toLinearMap
  refine (P.compatible_iff c σ).mpr ⟨h,⟨⟨f,?_⟩,rfl⟩⟩
  apply colinear_of_lieIntertwining_of_connected R.separates hc
  intro D v
  change f (coactComponent (tangentFunctional B D) v) =
    coactComponent (tangentFunctional B D) (f v)
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x v =>
    rw [differential_tensor,R.adjoint_differential,map_add]
    change σ ⁅P.inclusion D,x⁆ v + σ x (coactComponent (tangentFunctional B D) v) =
      coactComponent (tangentFunctional B D) (σ x v)
    rw [σ.map_lie,← h]
    exact sub_add_cancel _ _

end ClassicalFPP.CompactFactor
