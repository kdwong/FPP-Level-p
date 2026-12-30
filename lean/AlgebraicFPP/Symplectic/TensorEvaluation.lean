import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourZeroSignDetectionTensor

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour
variable {g W W' U V M : Type}
    [AddCommGroup g] [Module ℂ g] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

def evaluatedActionTensor (j : M →ₗ[ℂ] g) (d : g →ₗ[ℂ] Module.End ℂ W)
    (e : Module.Dual ℂ W) (f : U →ₗ[ℂ] W) : Module.Dual ℂ (M ⊗[ℂ] U) :=
  e.comp ((TensorProduct.lift d).comp (TensorProduct.map j f))

theorem evaluatedActionTensor_tmul (j : M →ₗ[ℂ] g) (d : g →ₗ[ℂ] Module.End ℂ W)
    (e : Module.Dual ℂ W) (f : U →ₗ[ℂ] W) (X : M) (u : U) :
    evaluatedActionTensor j d e f (X ⊗ₜ[ℂ] u) = e (d (j X) (f u)) := rfl

theorem evaluatedActionTensor_sub (j : M →ₗ[ℂ] g)
    (d : g →ₗ[ℂ] Module.End ℂ W) (e : Module.Dual ℂ W) (f : U →ₗ[ℂ] W)
    (d' : g →ₗ[ℂ] Module.End ℂ W') (e' : Module.Dual ℂ W') (f' : U →ₗ[ℂ] W')
    (ζ : Module.Dual ℂ g) (t : Module.Dual ℂ M) (q : Module.Dual ℂ V)
    (I : U →ₗ[ℂ] V) (a b : ℂ)
    (he : ∀ u, e (f u) = q (I u))
    (hζ : ∀ X, ζ (j X) = b * t X)
    (h : ∀ Y u, e' (d' Y (f' u)) - e (d Y (f u)) = (a * ζ Y) • e (f u)) :
    evaluatedActionTensor j d' e' f' - evaluatedActionTensor j d e f =
      (a * b) • (TensorProduct.dualDistrib ℂ M V (t ⊗ₜ[ℂ] q)).comp
        (TensorProduct.map LinearMap.id I) := by
  apply TensorProduct.ext'
  intro X u
  rw [LinearMap.sub_apply, evaluatedActionTensor_tmul, evaluatedActionTensor_tmul,h,hζ,he]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.dualDistrib_apply, smul_eq_mul,mul_assoc]

end ClassicalFPP.SectionFour
