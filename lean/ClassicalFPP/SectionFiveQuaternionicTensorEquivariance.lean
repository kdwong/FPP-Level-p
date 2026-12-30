import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Equivariance after a change of basis in the second tensor factor. -/

open scoped TensorProduct
namespace ClassicalFPP.SectionFive

/-- If `e` intertwines `B` and `C`, precomposing an equivariant map `E`
with the tensor product of the identity and `e` preserves equivariance. -/
theorem tensorEquivariance_comp_congr
    {k U V W T : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup T] [Module k T]
    (E : U ⊗[k] W →ₗ[k] T) (e : V ≃ₗ[k] W)
    (A : Module.End k U) (B : Module.End k V) (C : Module.End k W) (D : Module.End k T)
    (he : ∀ y, e (B y) = C (e y))
    (hE : ∀ z, E (TensorProduct.map A C z) = D (E z)) (w : U ⊗[k] V) :
    let J := E.comp (TensorProduct.congr (LinearEquiv.refl k U) e).toLinearMap
    J (TensorProduct.map A B w) = D (J w) := by
  intro J
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simpa only [J, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.map_tmul, he] using hE (x ⊗ₜ[k] e y)

end ClassicalFPP.SectionFive
