import ClassicalFPP.SymmetricPowerHomogeneous
import ClassicalFPP.SymmetricPowerLinearEquiv

/-! The full algebraic-point action on homogeneous symmetric coefficients. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
local notation "S" => SymmetricAlgebra ℂ X.V
local notation "ι" => SymmetricAlgebra.ι ℂ X.V

theorem symmetricAlgebra_coaction :
    (symmetricAlgebra X).coaction = SymmetricAlgebraCoaction.comodule X.coaction := by
  unfold symmetricAlgebra
  exact coaction_ofCoefficients _ _ _ _

private def symmetricPointAlgebraHom (p : B →ₐ[ℂ] ℂ) : S →ₐ[ℂ] S :=
  ((Algebra.TensorProduct.rid ℂ ℂ S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ S) p)).comp
      (SymmetricAlgebraCoaction.algebraMap X.coaction)

private theorem symmetricPointAlgebraHom_apply (p : B →ₐ[ℂ] ℂ) (a : S) :
    symmetricPointAlgebraHom X p a = atPoint p (symmetricAlgebra X).coaction a := by
  have h : ((Algebra.TensorProduct.rid ℂ ℂ S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ S) p)).toLinearMap =
      LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.rid ℂ ℂ S (a ⊗ₜ[ℂ] p b) = p b • a
    rfl
  rw [symmetricAlgebra_coaction]
  exact LinearMap.congr_fun h (SymmetricAlgebraCoaction.algebraMap X.coaction a)

theorem symmetricAlgebra_atPoint_ι (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (symmetricAlgebra X).coaction (ι v) = ι (atPoint p X.coaction v) := by
  rw [symmetricAlgebra_coaction]
  change LinearMap.tensorComponent p.toLinearMap
    (SymmetricAlgebraCoaction.algebraMap X.coaction (ι v)) = _
  rw [SymmetricAlgebraCoaction.algebraMap_ι, LinearMap.rTensor_def,
    LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

/-- The canonical identification with symmetric tensors intertwines
the action of every point of the full compact inducing group. -/
theorem symmetricPowerHomogeneousMap_atPoint (n : ℕ) (p : B →ₐ[ℂ] ℂ)
    (z : Sym[ℂ]^n X.V) :
    atPoint p (symmetricHomogeneous X n).coaction (symmetricPowerHomogeneousMap X n z) =
      symmetricPowerHomogeneousMap X n (symmetricPowerLinearMap (atPoint p X.coaction) n z) := by
  have h : (symmetricPointAlgebraHom X p).toLinearMap.comp
      (SymmetricPowerAlgebra.inclusion n) =
      (SymmetricPowerAlgebra.inclusion n).comp
        (symmetricPowerLinearMap (atPoint p X.coaction) n) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) X.V)
    intro v
    change symmetricPointAlgebraHom X p
      (SymmetricPowerAlgebra.inclusion n (SymmetricPower.tprod ℂ v)) =
      SymmetricPowerAlgebra.inclusion n
        (symmetricPowerLinearMap (atPoint p X.coaction) n (SymmetricPower.tprod ℂ v))
    rw [SymmetricPowerAlgebra.inclusion_tprod, symmetricPowerLinearMap_tprod,
      SymmetricPowerAlgebra.inclusion_tprod, map_prod]
    simp only [symmetricPointAlgebraHom_apply, symmetricAlgebra_atPoint_ι, Function.comp_apply]
  apply Subtype.ext
  let H := symmetricHomogeneousSubmodule X n
  have hi := atPoint_natural p H.inclusion
    H.inclusion_intertwines.2.symm (symmetricPowerHomogeneousMap X n z)
  exact hi.symm.trans ((symmetricPointAlgebraHom_apply X p
    (SymmetricPowerAlgebra.inclusion n z)).symm.trans (LinearMap.congr_fun h z))

/-- The inverse homogeneous coordinates give the usual symmetric-power
action on the literal symmetric tensor space. -/
theorem symmetricPowerHomogeneousEquiv_symm_atPoint [FiniteDimensional ℂ X.V]
    (n : ℕ) (p : B →ₐ[ℂ] ℂ) (a : (symmetricHomogeneous X n).V) :
    (symmetricPowerHomogeneousEquiv X n).symm
        (atPoint p (symmetricHomogeneous X n).coaction a) =
      symmetricPowerLinearMap (atPoint p X.coaction) n
        ((symmetricPowerHomogeneousEquiv X n).symm a) := by
  apply (symmetricPowerHomogeneousEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((symmetricPowerHomogeneousMap_atPoint X n p
    ((symmetricPowerHomogeneousEquiv X n).symm a)).symm.trans
      (congrArg (atPoint p (symmetricHomogeneous X n).coaction)
        ((symmetricPowerHomogeneousEquiv X n).apply_symm_apply a))).symm

end ClassicalFPP.Representations
