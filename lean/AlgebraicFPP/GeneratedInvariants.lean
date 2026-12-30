import AlgebraicFPP.GeneratedPointAction
import AlgebraicFPP.ExponentialFixed

/-! Fixed vectors of the tangent space of a generated algebraic subgroup. -/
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

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open TauCeti.Comodule
variable (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  (v : V) (hv : letI := c; ∀ D ∈ U, lieAction V D v = 0)

include hv in
theorem fixed_of_lie (x : generated U) : atPoint (complexPoint A x.val.ofConv) c v = v := by
  let p := (complexPointHom A).comp (generated U).subtype
  refine generated_fixed U p c v ?_ x
  intro D Z hD hZ t
  have h : Exponential D t (complexPoint A (exponentialPoint Z t).ofConv) := hZ.expansion t
  exact h.fixed c v (hv D hD)

include hv in
/-- Every vector annihilated by the specified Lie algebra is
annihilated by the entire tangent algebra of its algebraic closure. -/
theorem tangent_fixed (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate U)) :
    letI := c
    lieAction V (coordinateTangentMap (restrict U) E) v = 0 := by
  letI := c
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let a := matrixCoefficient (C := B) l v
  have he : restrict U a = algebraMap ℂ (ℂ ⊗[ℝ] coordinate U) (l v) := by
    apply separating (generated U)
    intro x
    have hx : complexPoint A x.val.ofConv a =
        l (atPoint (complexPoint A x.val.ofConv) c v) :=
      coefficient_component c (complexPoint A x.val.ofConv).toLinearMap l v
    rw [fixed_of_lie U c v hv] at hx
    change complexPoint _ _ (restriction (generated U) a) = _
    rw [complex_restrict,hx,AlgHom.commutes,Algebra.algebraMap_self_apply]
  change l (coactComponent (tangentFunctional (B) (coordinateTangentMap (restrict U) E)) v) = 0
  rw [← coefficient_component c,coordinateTangentMap_functional]
  change tangentFunctional _ E (restrict U a) = 0
  rw [he]
  change Coalgebra.counit (R := ℂ) (E.val (algebraMap ℂ _ (l v))) = 0
  rw [E.val.map_algebraMap,map_zero]

end ClassicalFPP.CompactFactor
