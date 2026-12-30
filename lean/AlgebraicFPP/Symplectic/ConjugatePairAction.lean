import AlgebraicFPP.Symplectic.ConjugatePairs
import AlgebraicFPP.Symplectic.SemilinearPairMap

/-! The conjugate representation for a pair with conjugate Lie algebra. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}

namespace PairAntiEquiv

open Representations

variable [R : P.Presentation] [S : Q.Presentation]
    (E : PairAntiEquiv P Q γ) (X : Representations.{u} P)

local notation "Vbar" => ConjugateSpace X.V
local notation "barMap" => ConjugateSpace.of X.V
local notation "Cbar" => conjugateCoaction γ X.coaction S.separates

private def conjugateAction : h →ₗ⁅ℂ⁆ Module.End ℂ Vbar where
  toFun x := (barMap).conjRingEquiv (X.action (E.symm.lie x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (barMap).surjective z
    change barMap (X.action (E.symm.lie (a • x)) ((barMap).symm (barMap v))) =
      a • barMap (X.action (E.symm.lie x) ((barMap).symm (barMap v)))
    rw [(barMap).symm_apply_apply, map_smulₛₗ, map_smul, LinearMap.smul_apply, map_smulₛₗ]
    simp
  map_lie' := by
    intro x y
    rw [E.symm.bracket, LieHom.map_lie]
    simp only [Ring.lie_def, map_sub, map_mul]

@[simp] private theorem conjugateAction_apply (x : h) (v : X.V) :
    conjugateAction E X x (barMap v) = barMap (X.action (E.symm.lie x) v) := by
  change barMap (X.action (E.symm.lie x) ((barMap).symm (barMap v))) = _
  rw [(barMap).symm_apply_apply]

/-- Conjugation of a module for a real algebraic pair. -/
abbrev obj : Representations.{u} Q :=
  Representations.ofCoefficients (ModuleCat.of ℂ Vbar) (conjugateAction E X)
    (Cbar) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      apply LinearMap.ext
      intro z
      obtain ⟨v, rfl⟩ := (barMap).surjective z
      change conjugateAction E X (Q.inclusion D) (barMap v) =
        LinearMap.tensorComponent (tangentFunctional B D)
          (conjugateCoactionMap γ X.coaction (barMap v))
      rw [conjugateAction_apply, conjugateCoactionMap_component, γ.functional_tangent,
        E.symm.inclusion]
      exact congrArg barMap (LinearMap.congr_fun (X.differential (γ.tangent D)) v)
    · let _ := Cbar
      let _ := Q.adjoint
      let _ := tensor ℂ B h Vbar
      let F := TensorProduct.lift (conjugateAction E X).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints S.separates
      intro p
      change ∀ z, F (atPoint p (tensor ℂ B h Vbar) z) = atPoint p Cbar (F z)
      have he : F.comp (atPoint p (tensor ℂ B h Vbar)) = (atPoint p Cbar).comp F := by
        apply TensorProduct.ext'
        intro x z
        obtain ⟨v, rfl⟩ := (barMap).surjective z
        let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
        simp only [LinearMap.comp_apply, atPoint_tensor p Q.adjoint Cbar, F,
          TensorProduct.lift.tmul, LieHom.coe_toLinearMap]
        change conjugateAction E X (atPoint q.ofConv Q.adjoint x) (atPoint q.ofConv Cbar (barMap v)) =
          atPoint q.ofConv Cbar (conjugateAction E X x (barMap v))
        rw [conjugateCoaction_atPoint, conjugateAction_apply, E.symm.adjoint,
          conjugateAction_apply, conjugateCoaction_atPoint, X.atPoint_action]
      exact LinearMap.congr_fun he


theorem coaction : (E.obj X).coaction = Cbar :=
  S.action_injective (Representations.action_coaction (E.obj X))

/-- The conjugate-linear equivalence on the spaces of the two representations. -/
def iso : AntiIso γ.equiv E.lie X (E.obj X) where
  e := ConjugateSpace.of X.V
  lie x v := by
    change barMap (X.action x v) = conjugateAction E X (E.lie x) (barMap v)
    rw [conjugateAction_apply]
    change _ = barMap (X.action (E.lie.symm (E.lie x)) v)
    rw [E.lie.symm_apply_apply]
  compact v := by
    unfold Representations.coact
    rw [E.coaction]
    change conjugateCoactionMap γ X.coaction (barMap v) = _
    change TensorProduct.congr barMap γ.equiv (X.coact ((barMap).symm (barMap v))) =
      TensorProduct.congr barMap γ.equiv (X.coact v)
    rw [(barMap).symm_apply_apply]

def transport : AntiTransport.{u} P Q γ.equiv E.lie where
  obj := E.obj
  iso := E.iso
  onto Y := by
    refine ⟨E.symm.obj Y,⟨?_⟩⟩
    have L := (E.symm.iso Y).symm
    rw [γ.symm_equiv] at L
    exact L

end PairAntiEquiv
end ClassicalFPP
