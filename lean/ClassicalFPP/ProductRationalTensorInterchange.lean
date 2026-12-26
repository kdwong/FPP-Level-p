import ClassicalFPP.TensorRepresentationInterchange
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Interchange of four rational tensor factors over a compact product. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Representation WithConv ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {G H U V W Z : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

/-- The canonical interchange of four tensor factors is a morphism of
rational representations of the product compact group. -/
def productRationalTensorInterchangeHom
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (c₁ : RationalRepresentation A₁ U) (d₁ : RationalRepresentation A₁ V)
    (c₂ : RationalRepresentation A₂ W) (d₂ : RationalRepresentation A₂ Z) :
    letI := c₁
    letI := d₁
    letI := c₂
    letI := d₂
    let s₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₁) U V
    let s₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₂) W Z
    let s := productRationalTensor s₁ s₂
    let t₁ := productRationalTensor c₁ c₂
    let t₂ := productRationalTensor d₁ d₂
    letI := t₁
    letI := t₂
    let t := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (U ⊗[ℂ] W) (V ⊗[ℂ] Z)
    letI := s
    letI := t
    Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      ((U ⊗[ℂ] V) ⊗[ℂ] (W ⊗[ℂ] Z))
      ((U ⊗[ℂ] W) ⊗[ℂ] (V ⊗[ℂ] Z)) := by
  letI := c₁
  letI := d₁
  letI := c₂
  letI := d₂
  let s₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₁) U V
  let s₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₂) W Z
  let s := productRationalTensor s₁ s₂
  let t₁ := productRationalTensor c₁ c₂
  let t₂ := productRationalTensor d₁ d₂
  letI := t₁
  letI := t₂
  let t := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (U ⊗[ℂ] W) (V ⊗[ℂ] Z)
  letI := s
  letI := t
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  let E := externalTensorRepresentationInterchange
    ((pointRepresentation c₁).comp ε₁) ((pointRepresentation d₁).comp ε₁)
    ((pointRepresentation c₂).comp ε₂) ((pointRepresentation d₂).comp ε₂)
  let Rsrc := Representation.tprod
    ((Representation.tprod ((pointRepresentation c₁).comp ε₁)
      ((pointRepresentation d₁).comp ε₁)).comp (MonoidHom.fst G H))
    ((Representation.tprod ((pointRepresentation c₂).comp ε₂)
      ((pointRepresentation d₂).comp ε₂)).comp (MonoidHom.snd G H))
  let Rtgt :=
    (Representation.tprod
      (((pointRepresentation c₁).comp ε₁).comp (MonoidHom.fst G H))
      (((pointRepresentation c₂).comp ε₂).comp (MonoidHom.snd G H))).tprod
      (Representation.tprod
        (((pointRepresentation d₁).comp ε₁).comp (MonoidHom.fst G H))
        (((pointRepresentation d₂).comp ε₂).comp (MonoidHom.snd G H)))
  have hs : (pointRepresentation s).comp ε = Rsrc := by
    rw [productRationalTensor_pointRepresentation ε₁ ε₂ s₁ s₂]
    rw [pointRepresentation_tensor ε₁ c₁ d₁,
      pointRepresentation_tensor ε₂ c₂ d₂]
  have ht := pointRepresentation_tensor ε t₁ t₂
  rw [productRationalTensor_pointRepresentation ε₁ ε₂ c₁ c₂,
    productRationalTensor_pointRepresentation ε₁ ε₂ d₁ d₂] at ht
  let f : IntertwiningMap
      ((RationalComodule.pointRepresentation
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) s).comp ε)
      ((RationalComodule.pointRepresentation
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) t).comp ε) := by
    refine ⟨(TensorProduct.tensorTensorTensorComm ℂ U V W Z).toLinearMap, ?_⟩
    intro k
    rw [hs, ht]
    apply LinearMap.ext
    intro x
    exact E.toIntertwiningMap.isIntertwining _ _ k x
  exact (restrictionHomEquiv ε hsep s t).symm f

/-- The underlying map of rational tensor interchange is the canonical
linear equivalence of four tensor factors. -/
theorem productRationalTensorInterchangeHom_toLinearMap
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (c₁ : RationalRepresentation A₁ U) (d₁ : RationalRepresentation A₁ V)
    (c₂ : RationalRepresentation A₂ W) (d₂ : RationalRepresentation A₂ Z) :
    letI := c₁
    letI := d₁
    letI := c₂
    letI := d₂
    let s₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₁) U V
    let s₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₂) W Z
    letI := productRationalTensor s₁ s₂
    letI := productRationalTensor c₁ c₂
    letI := productRationalTensor d₁ d₂
    letI := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (U ⊗[ℂ] W) (V ⊗[ℂ] Z)
    (productRationalTensorInterchangeHom ε₁ ε₂ h₁ h₂ c₁ d₁ c₂ d₂).toLinearMap =
      (TensorProduct.tensorTensorTensorComm ℂ U V W Z).toLinearMap := by
  ext u v w z
  change (TensorProduct.tensorTensorTensorComm ℂ U V W Z)
    (u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] z)) = _
  rfl

/-- Rational tensor interchange preserves occurrence of every compact type. -/
theorem occurs_productRationalTensor_interchange
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (c₁ : RationalRepresentation A₁ U) (d₁ : RationalRepresentation A₁ V)
    (c₂ : RationalRepresentation A₂ W) (d₂ : RationalRepresentation A₂ Z)
    (θ : CompactType (A₁ ⊗[ℝ] A₂)) :
    letI := c₁
    letI := d₁
    letI := c₂
    letI := d₂
    let s₁ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₁) U V
    let s₂ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₂) W Z
    let s := productRationalTensor s₁ s₂
    let t₁ := productRationalTensor c₁ c₂
    let t₂ := productRationalTensor d₁ d₂
    letI := t₁
    letI := t₂
    let t := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (U ⊗[ℂ] W) (V ⊗[ℂ] Z)
    θ.Occurs s → θ.Occurs t := by
  letI := c₁
  letI := d₁
  letI := c₂
  letI := d₂
  intro s₁ s₂ s t₁ t₂ t hocc
  letI := s
  letI := t
  let F := productRationalTensorInterchangeHom ε₁ ε₂ h₁ h₂ c₁ d₁ c₂ d₂
  have hF : Function.Injective F := by
    change Function.Injective F.toLinearMap
    rw [productRationalTensorInterchangeHom_toLinearMap ε₁ ε₂ h₁ h₂ c₁ d₁ c₂ d₂]
    exact (TensorProduct.tensorTensorTensorComm ℂ U V W Z).injective
  exact SectionFour.compactType_occurs_rationalHom s t F hF θ hocc

end ClassicalFPP
