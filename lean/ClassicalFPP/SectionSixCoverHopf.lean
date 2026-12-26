import ClassicalFPP.SectionSixCoverCoalgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! The inverse and the projection on the determinant double cover. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.DeterminantRoot

open Coalgebra Bialgebra HopfAlgebra WithConv
variable {D : Type*} [CommRing D] [HopfAlgebra ℂ D] (a : GroupLike ℂ D)
local notation "T" => Ring a.val
local notation "u" => z a.val
local notation "ι" => incl a.val
attribute [local instance] bialgebra

def coordinate : D →ₐc[ℂ] T :=
  BialgHom.ofAlgHom ι (AlgHom.toLinearMap_injective (augmentation_incl a))
    (AlgHom.toLinearMap_injective (coproduct_incl a).symm)

theorem group_like : IsGroupLikeElem ℂ (u) where
  counit_eq_one := by
    change augmentation a u = _
    rw [augmentation, lift_z]
  comul_eq_tmul_self := by
    change coproduct a u = _
    rw [coproduct, lift_z]

private theorem inverse_mul :
    (ι (antipode ℂ a.val) * u) * u = 1 := by
  rw [mul_assoc, ← sq, z_sq, ← map_mul, a.isGroupLikeElem_val.antipode_mul_cancel, map_one]

/-- Inversion on the covering group sends the extra coordinate to
the product of this coordinate with the inverse determinant. -/
def inverse : T →ₐ[ℂ] T :=
  lift a.val ((incl a.val).comp (antipodeAlgHom ℂ D)) (ι (antipode ℂ a.val) * u)
    (by
      change _ = ι (antipode ℂ a.val)
      rw [sq, ← mul_assoc, mul_right_comm, inverse_mul, one_mul])

private theorem antipode_identity (f g : T →ₐ[ℂ] T)
    (h : toConv (f.comp (coordinate a).toAlgHom) *
      toConv (g.comp (coordinate a).toAlgHom) = 1) (hu : f (u) * g (u) = 1) :
    (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).comp (comulAlgHom ℂ T) =
      (Algebra.ofId ℂ T).comp (counitAlgHom ℂ T) := by
  apply hom_ext
  · intro x
    have he := AlgHom.convMul_comp_bialgHom_distrib (toConv f) (toConv g) (coordinate a)
    change ((toConv f * toConv g).ofConv.comp (coordinate a).toAlgHom) =
      ofConv (toConv (f.comp (coordinate a).toAlgHom) *
        toConv (g.comp (coordinate a).toAlgHom)) at he
    rw [h] at he
    have hx : (toConv f * toConv g) (coordinate a x) = algebraMap ℂ T (counit x) :=
      DFunLike.congr_fun he x
    rw [AlgHom.convMul_apply] at hx
    change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) (comul (coordinate a x)) =
      algebraMap ℂ T (counit (coordinate a x))
    rw [CoalgHomClass.counit_comp_apply]
    exact hx
  · change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) (comul (u)) =
      algebraMap ℂ T (counit (u))
    rw [(group_like a).counit_eq_one, (group_like a).comul_eq_tmul_self,
      Algebra.TensorProduct.lift_tmul, hu, map_one]

private theorem inverse_coordinate :
    toConv ((inverse a).comp (coordinate a).toAlgHom) =
      (toConv (coordinate a).toAlgHom)⁻¹ := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  change inverse a (incl a.val x) = ι (antipode ℂ x)
  rw [inverse, lift_incl]
  rfl

/-- The Hopf algebra representing pairs $(g,z)$ with $z^2 = a(g)$. -/
@[instance_reducible] def hopf : HopfAlgebra ℂ T :=
  HopfAlgebra.ofAlgHom (inverse a)
    (antipode_identity a _ _ (by rw [inverse_coordinate]; exact inv_mul_cancel _)
      (by rw [inverse, lift_z, AlgHom.id_apply]; exact inverse_mul a))
    (antipode_identity a _ _ (by rw [inverse_coordinate]; exact mul_inv_cancel _)
      (by rw [mul_comm, inverse, lift_z, AlgHom.id_apply]; exact inverse_mul a))

end ClassicalFPP.SectionSix.DeterminantRoot
