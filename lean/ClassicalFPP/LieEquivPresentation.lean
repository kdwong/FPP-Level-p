import SharedGK.Modules.Extension
import ClassicalFPP.ParabolicEnvelopingAction

/-! An isomorphism of Lie algebras preserving the adjoint coaction and
the compact tangent map identifies the two presentations. -/
noncomputable section

open LieAlgebra TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.GKCoordinates.Presentation

variable {A g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} (R : P.Presentation) (Q : GKCoordinates A h)

/-- Transport the Lie algebra in the pair while retaining the compact group. -/
def ofLieEquiv (p : h ≃ₗ⁅ℂ⁆ g)
    (hi : p.toLieHom.comp Q.inclusion = P.inclusion)
    (hc : (p.toLinearEquiv.toLinearMap.rTensor A).comp Q.adjoint.coact =
      P.adjoint.coact.comp p.toLinearEquiv.toLinearMap) : Q.Presentation := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ h := Module.Finite.equiv p.symm.toLinearEquiv
  have hi' : p.symm.toLieHom.comp P.inclusion = Q.inclusion := by
    rw [← hi]
    exact LieHom.ext fun D ↦ p.symm_apply_apply _
  have hinj : Function.Injective Q.inclusion := by
    intro x y he
    apply R.injective
    rw [← hi]
    exact congrArg p he
  have ht : (p.symm.toLinearEquiv.toLinearMap.rTensor A).comp P.adjoint.coact =
      Q.adjoint.coact.comp p.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := p.surjective x
    have he : p.toLinearEquiv.rTensor A (Q.adjoint.coact y) =
        P.adjoint.coact (p y) := LinearMap.congr_fun hc y
    change (p.toLinearEquiv.rTensor A).symm (P.adjoint.coact (p y)) =
      Q.adjoint.coact (p.symm (p y))
    rw [← he, LinearEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
  refine R.extendLie Q hinj
    (EnvelopingCoaction.preservesBracket_of_injective _ _ R.preservesBracket
      p.toLieHom p.injective hc) ?_ p.symm.toLieHom hi' ht
  intro D x
  obtain ⟨y, rfl⟩ := p.symm.surjective x
  have he : Q.adjoint.coact (p.symm y) =
      TensorProduct.map p.symm.toLinearEquiv.toLinearMap (LinearMap.id : A →ₗ[ℂ] A)
        (P.adjoint.coact y) := (LinearMap.congr_fun ht y).symm
  change LinearMap.tensorComponent (tangentFunctional A D)
    (Q.adjoint.coact (p.symm y)) = ⁅Q.inclusion D, p.symm y⁆
  rw [← hi', LieHom.comp_apply, he, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact (congrArg p.symm (R.adjoint_differential D y)).trans (p.symm.map_lie _ _)

end ClassicalFPP.GKCoordinates.Presentation
