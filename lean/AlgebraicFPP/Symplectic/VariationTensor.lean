import AlgebraicFPP.Symplectic.CompactVariation

/-! Restriction of the infinitesimal action to a tensor of compact vectors. -/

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

namespace CompactVariation

variable {A g W : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] [AddCommGroup W] [Module ℂ W]
    {S : Representations.{0} P} (D : CompactVariation S W)

variable {V : Type} [AddCommGroup V] [Module ℂ V] (u : V →ₗ[ℂ] S.V)

/-- The action map on the tensor of the Lie algebra with a fixed compact type. -/
def tensorAction (u : V →ₗ[ℂ] S.V) (T : g →ₗ[ℂ] Module.End ℂ S.V) :
    (g ⊗[ℂ] V) →ₗ[ℂ] S.V :=
  (TensorProduct.lift T).comp (TensorProduct.map LinearMap.id u)

theorem tensorAction_apply (T : g →ₗ[ℂ] Module.End ℂ S.V) (X : g) (v : V) :
    tensorAction (S := S) u T (X ⊗ₜ[ℂ] v) = T X (u v) := rfl

theorem tensor_affine (s : Bool) (t : ℂ) (z : g ⊗[ℂ] V) :
    tensorAction (S := S) u (D.act s t) z = tensorAction (S := S) u (D.act s 0) z +
      t • tensorAction (S := S) u D.derivative z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,smul_zero,add_zero]
  | tmul X v => exact D.affine s t X (u v)
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy,smul_add,add_add_add_comm]

/-- The same intertwiner, expressed in fixed compact coordinates. -/
def transported {t : ℂ} (f : D.series true t ⟶ D.series false (-t)) : Module.End ℂ S.V :=
  (D.E false (-t)).symm.toLinearMap.comp ((Representations.linearMap f).comp
    (D.E true t).toLinearMap)

theorem transported_apply {t : ℂ} (f : D.series true t ⟶ D.series false (-t)) (x : S.V) :
    D.E false (-t) (D.transported f x) = Representations.linearMap f (D.E true t x) :=
  LinearEquiv.apply_symm_apply _ _

/-- Normalization on the lowest compact type implies intertwining on
the whole first tensor level, before projection to any one type. -/
theorem tensor_intertwines {t : ℂ} (f : D.series true t ⟶ D.series false (-t))
    (low : ∀ v : V, D.transported f (u v) = u v) (z : g ⊗[ℂ] V) :
    D.transported f (tensorAction (S := S) u (D.act true t) z) =
      tensorAction (S := S) u (D.act false (-t)) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul X v =>
    have e := D.transported_apply f (u v)
    rw [low] at e
    apply (D.E false (-t)).injective
    rw [D.transported_apply,tensorAction_apply,tensorAction_apply,D.act_apply,D.act_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,e]
    exact (Representations.morphism_intertwines f).1 X _

end CompactVariation
end ClassicalFPP.OrdinaryInduction
