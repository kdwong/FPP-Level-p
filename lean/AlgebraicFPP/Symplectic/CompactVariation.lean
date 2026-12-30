import ClassicalFPP.OrdinaryInductionAffineAction

/-! Simultaneous variation of a standard module and its opposite. -/

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

/-- Two families on the same compact representation with a fixed
inducing fibre. In each family the parameter increases in the same
direction. In the opposite series it will be evaluated at minus t. -/
structure CompactVariation {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (S : Representations.{0} P) (W : Type) [AddCommGroup W] [Module ℂ W] where
  series : Bool → ℂ → Representations.{0} P
  E : ∀ s t, S.V ≃ₗ[ℂ] (series s t).V
  compact : ∀ s t, (E s t).toLinearMap.rTensor A ∘ₗ S.coact =
    (series s t).coact ∘ₗ (E s t).toLinearMap
  value : S.V →ₗ[ℂ] W
  separates : ∀ x : S.V, (∀ k : WithConv (A →ₐ[ℂ] ℂ), value (atPoint k.ofConv S.coaction x) = 0) → x = 0
  slope : Module.Dual ℂ g
  atIdentity : ∀ s t X x,
    value ((E s t).symm ((series s t).action X (E s t x))) -
      value ((E s 0).symm ((series s 0).action X (E s 0 x))) = (t * slope X) • value x

namespace CompactVariation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] [AddCommGroup W] [Module ℂ W]
    {S : Representations.{0} P} (D : CompactVariation S W)

def act (s : Bool) (t : ℂ) : g →ₗ[ℂ] Module.End ℂ S.V :=
  ((D.E s t).symm.conjAlgEquiv ℂ).toLinearMap.comp (D.series s t).action.toLinearMap

theorem act_apply (s : Bool) (t : ℂ) (X : g) (x : S.V) :
    D.act s t X x = (D.E s t).symm ((D.series s t).action X (D.E s t x)) := rfl

theorem covariant (s : Bool) (t : ℂ) (k : WithConv (A →ₐ[ℂ] ℂ)) (X : g) (x : S.V) :
    atPoint k.ofConv S.coaction (D.act s t X x) =
      D.act s t (atPoint k.ofConv P.adjoint X) (atPoint k.ofConv S.coaction x) := by
  have eq (w : S.V) : atPoint k.ofConv (D.series s t).coaction (D.E s t w) =
      D.E s t (atPoint k.ofConv S.coaction w) :=
    atPoint_natural k.ofConv (c := S.coaction) (d := (D.series s t).coaction)
      (D.E s t).toLinearMap (D.compact s t) w
  apply (D.E s t).injective
  rw [← eq,D.act_apply,D.act_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    ← eq]
  exact (D.series s t).atPoint_action k.ofConv X (D.E s t x)

def derivative : g →ₗ[ℂ] Module.End ℂ S.V := D.act true 1 - D.act true 0

theorem eval_derivative (X : g) (x : S.V) :
    D.value (D.derivative X x) = D.slope X • D.value x := by
  change D.value (D.act true 1 X x - D.act true 0 X x) = _
  rw [map_sub,D.act_apply,D.act_apply,D.atIdentity,one_mul]

/-- The coefficient of the parameter is the same in the two families.
Equality on all compact translates follows from equality at the identity. -/
theorem affine (s : Bool) (t : ℂ) (X : g) (x : S.V) :
    D.act s t X x = D.act s 0 X x + t • D.derivative X x := by
  apply sub_eq_zero.mp
  apply D.separates
  intro k
  let Y := atPoint k.ofConv P.adjoint X
  let y := atPoint k.ofConv S.coaction x
  have h : atPoint k.ofConv S.coaction (D.derivative X x) = D.derivative Y y := by
    change atPoint k.ofConv S.coaction (D.act true 1 X x - D.act true 0 X x) = _
    rw [map_sub,D.covariant,D.covariant]
    rfl
  rw [map_sub,map_add,map_smul,h,D.covariant,D.covariant,
    map_sub,map_add,map_smul,D.eval_derivative,← sub_sub,smul_smul]
  rw [D.act_apply,D.act_apply]
  exact sub_eq_zero.mpr (D.atIdentity s t Y y)

end CompactVariation
end ClassicalFPP.OrdinaryInduction
