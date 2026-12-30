import ClassicalFPP.ProductRationalCompactIsomorphisms
import SharedGK.Modules.Basic

/-! Equivariance of a linear map on an external tensor product may be
tested on pure tensors at a separating family of pairs of points. -/
noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 545000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

theorem product_colinear_of_point_tensor
    {A₁ A₂ G H U W X : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ W)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) X)
    (E : U ⊗[ℂ] W ≃ₗ[ℂ] X)
    (hK : ∀ k l v w, E (atPoint (ε₁ k).ofConv c₁ v ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv c₂ w) =
      atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k,l)).ofConv c (E (v ⊗ₜ[ℂ] w))) :
    E.toLinearMap.rTensor (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ∘ₗ (productRationalTensor c₁ c₂).coact =
      c.coact ∘ₗ E.toLinearMap := by
  let d := productRationalTensor c₁ c₂
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  apply colinear_of_separatingPoints (c := d) (d := c)
    (fun kl : G × H ↦ ((ε) kl).ofConv)
    (productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂) E.toLinearMap
  rintro ⟨k,l⟩
  have hh : E.toLinearMap ∘ₗ atPoint ((ε) (k,l)).ofConv d =
      (atPoint ((ε) (k,l)).ofConv c) ∘ₗ E.toLinearMap := by
    apply TensorProduct.ext'
    intro v w
    change E (atPoint ((ε) (k,l)).ofConv
      (productRationalTensor c₁ c₂) (v ⊗ₜ[ℂ] w)) = _
    rw [productRationalTensor_atPoint,productPointHom_comp_inl,productPointHom_comp_inr]
    exact hK k l v w
  exact fun v ↦ LinearMap.congr_fun hh v

end ClassicalFPP
