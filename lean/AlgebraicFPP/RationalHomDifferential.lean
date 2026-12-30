import ClassicalFPP.RationalInvariantHom
import ClassicalFPP.RationalTangentJordan
import SharedGK.Modules.Basic

/-! Differentiation of the conjugation representation on linear maps with finite-dimensional source. -/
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

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable (hp : AlgebraicPointsSeparate B)

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)

theorem hom_differential (D : 𝔨) (f : U →ₗ[ℂ] V) (u : U) :
    letI := c
    letI := d
    letI := homComodule c d hp
    lieAction (B := B) (U →ₗ[ℂ] V) D f u =
      lieAction (B := B) V D (f u) - f (lieAction (B := B) U D u) := by
  letI := c
  letI := d
  letI := homComodule c d hp
  letI := tensor ℂ B (U →ₗ[ℂ] V) U
  let ev := TensorProduct.lift (LinearMap.id : (U →ₗ[ℂ] V) →ₗ[ℂ] U →ₗ[ℂ] V)
  let E : Hom ℂ B ((U →ₗ[ℂ] V) ⊗[ℂ] U) V := ⟨ev,by
    apply colinear_of_algebraicPoints hp
    intro p z
    let k := toConv p
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul g v =>
      rw [atPoint_tensor p (homComodule c d hp) c g v]
      change atPoint k.ofConv (homComodule c d hp) g (atPoint k.ofConv c v) =
        atPoint k.ofConv d (g v)
      rw [homComodule_atPoint,← atPoint_convMul,inv_mul_cancel,atPoint_convOne]⟩
  have h := differential_natural D E (f ⊗ₜ[ℂ] u)
  change coactComponent (tangentFunctional B D) (f u) =
    ev (coactComponent (tangentFunctional B D) (f ⊗ₜ[ℂ] u)) at h
  rw [differential_tensor] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

end ClassicalFPP.CompactFactor
