import SharedGK.Modules.Extension
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.RationalComoduleProduct

/-! An ABPTV pair with unchanged compact group in arbitrary Lie coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A H h : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing H] [LieAlgebra ℂ H]
  [LieRing h] [LieAlgebra ℂ h] (S : GKCoordinates A h) (e : H ≃ₗ⁅ℂ⁆ h)

def inLieCoordinates : GKCoordinates A H where
  inclusion := e.symm.toLieHom.comp S.inclusion
  adjoint := transport S.adjoint e.toLinearEquiv

/-- A change of Lie coordinates has the same algebraic compact group. -/
instance inLieCoordinatesPresentation [R : S.Presentation] :
    (inLieCoordinates S e).Presentation := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ H := Module.Finite.equiv e.symm.toLinearEquiv
  letI := S.adjoint
  letI := (inLieCoordinates S e).adjoint
  have hc := (transportHom S.adjoint e.toLinearEquiv).map_coact
  have ht : (e.symm.toLieHom.toLinearMap.rTensor A).comp S.adjoint.coact =
      (inLieCoordinates S e).adjoint.coact.comp e.symm.toLieHom.toLinearMap := by
    apply LinearMap.ext
    intro x
    change _ = (e.toLinearEquiv.rTensor A).symm (S.adjoint.coact (e (e.symm x)))
    rw [LieEquiv.apply_symm_apply]
    rfl
  refine R.extendLie _ (e.symm.injective.comp R.injective)
    (EnvelopingCoaction.preservesBracket_of_injective _ _ R.preservesBracket
      e.toLieHom e.injective hc) ?_ e.symm.toLieHom rfl ht
  intro D x
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  have he : (inLieCoordinates S e).adjoint.coact (e.symm y) =
      TensorProduct.map e.symm.toLinearEquiv.toLinearMap (LinearMap.id : A →ₗ[ℂ] A)
        (S.adjoint.coact y) := (LinearMap.congr_fun ht y).symm
  change LinearMap.tensorComponent (tangentFunctional A D)
    ((inLieCoordinates S e).adjoint.coact (e.symm y)) = ⁅e.symm (S.inclusion D), e.symm y⁆
  rw [he, LinearMap.tensorComponent_map, LinearMap.comp_id, ← LieEquiv.map_lie]
  exact congrArg e.symm (R.adjoint_differential D y)

variable [R : S.Presentation]

def inLieCoordinateModule (Z : Representations.{u} S) :
    Representations.{u} (inLieCoordinates S e) := by
  letI := S.adjoint
  letI := transport S.adjoint e.toLinearEquiv
  exact Representations.inflate (P := inLieCoordinates S e) (Q := S) e.toLieHom
    (LieHom.ext fun D ↦ e.apply_symm_apply (S.inclusion D))
    (transportHom S.adjoint e.toLinearEquiv).map_coact Z

theorem inLieCoordinateModule_coaction (Z : Representations.{u} S) :
    (inLieCoordinateModule S e Z).coaction = Z.coaction := by
  unfold inLieCoordinateModule
  exact Representations.inflate_coaction _ _ _ _

theorem inLieCoordinateModule_simple (Z : Representations.{u} S)
    (hZ : Z.IsIrreducible) : (inLieCoordinateModule S e Z).IsIrreducible := by
  change JointlySimple (inLieCoordinateModule S e Z).coaction (Z.action.comp e.toLieHom)
  rw [inLieCoordinateModule_coaction]
  refine ⟨hZ.1, ?_⟩
  intro M hM
  apply hZ.2 M
  intro X z hz
  obtain ⟨x, rfl⟩ := e.surjective X
  exact hM x z hz

end ClassicalFPP
