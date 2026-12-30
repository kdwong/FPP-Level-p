import ClassicalFPP.SectionTenTensorStabilizer
import ClassicalFPP.CanonicalProductPair

/-! The compact stabilizer in a product, in either order of the factors. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen

variable {A B U D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing U] [HopfAlgebra ℝ U] [CommRing D] [HopfAlgebra ℝ D]
  (a : (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) ≃ₐc[ℂ] (ℂ ⊗[ℝ] U))
  (p : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] D))

local notation "T" => ℂ ⊗[ℝ] U
local notation "J" => ℂ ⊗[ℝ] (D ⊗[ℝ] B)

/-- The restriction on the first factor, extended by the identity. -/
def productRestriction : T →ₐc[ℂ] J :=
  (productCoordinateLift A B (B := J) ((productCoordinateInl D B).comp p)
    (productCoordinateInr D B)).comp a.symm.toBialgHom

theorem productRestriction_tmul (x : ℂ ⊗[ℝ] A) (y : ℂ ⊗[ℝ] B) :
    productRestriction a p (a (productCoordinateTensorEquiv A B (x ⊗ₜ[ℂ] y))) =
      productCoordinateTensorEquiv D B (p x ⊗ₜ[ℂ] y) := by
  change productCoordinateLift A B (B := J) ((productCoordinateInl D B).comp p) (productCoordinateInr D B) (a.symm (a (productCoordinateTensorEquiv A B (x ⊗ₜ[ℂ] y)))) = _
  rw [BialgEquiv.symm_apply_apply,productCoordinateLift_tmul,productCoordinateTensorEquiv_tmul]
  rfl

theorem productRestriction_surjective (hp : Function.Surjective p) :
    Function.Surjective (productRestriction a p) :=
  tensor_quotient_surjective ((productCoordinateTensorEquiv A B).trans a.toAlgEquiv)
    (productCoordinateTensorEquiv D B) p.toAlgHom hp (productRestriction a p).toAlgHom
    (productRestriction_tmul a p)

/-- If the first factor contains the given vector, the second factor
acts trivially on that vector. Hence the stabilizer in the product is
the product of the first stabilizer with the full second group. -/
theorem productRestriction_kernel (hp : Function.Surjective p)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (X : V →ₗ[ℂ] V ⊗[ℂ] (ℂ ⊗[ℝ] A)) (Y : W →ₗ[ℂ] W ⊗[ℂ] T)
    (j : V →ₗ[ℂ] W) (hj : Function.Injective j) (v : V)
    (hY : Y (j v) = TensorProduct.map j
      (a.toAlgEquiv.toAlgHom.comp (productCoordinateInl A B).toAlgHom).toLinearMap (X v))
    (hk : RingHom.ker p.toAlgHom.toRingHom = rationalStabilizerIdeal X v) :
    RingHom.ker (productRestriction a p).toAlgHom.toRingHom = rationalStabilizerIdeal Y (j v) :=
  tensor_stabilizer_ker ((productCoordinateTensorEquiv A B).trans a.toAlgEquiv)
    (productCoordinateTensorEquiv D B) p.toAlgHom hp (productRestriction a p).toAlgHom
    (productRestriction_tmul a p) X Y
    (a.toAlgEquiv.toAlgHom.comp (productCoordinateInl A B).toAlgHom) j hj v hY
    (fun x ↦ congrArg a (productCoordinateTensorEquiv_inl A B x)) hk

end ClassicalFPP.SectionTen
