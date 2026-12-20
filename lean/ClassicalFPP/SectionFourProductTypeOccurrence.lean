import ClassicalFPP.SectionFourOriginalProductHighestFactors
import ClassicalFPP.ProductRationalOccurrences

/-! Actual occurring compact product types in the prescribed representation. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
universe u
variable {A₀ A₁ A₂ G H U W V : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V]

/-- Two occurring factor types give an actual occurring original type,
with the full rational tensor isomorphism retained. -/
theorem originalCompactType_product_occurrence
    (φ : (ℂ ⊗[ℝ] A₀) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (d : RationalRepresentation A₀ V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom d
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V)
    (hE : Function.Bijective E)
    (τ : CompactType A₁) (σ : CompactType A₂) (hτ : τ.Occurs d₁) (hσ : σ.Occurs d₂) :
    ∃ θ : CompactType A₀, θ.Occurs d ∧
      ∃ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
        Function.Bijective F ∧
        (TensorProduct.map F LinearMap.id).comp
          (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
            θ.action.coact.comp F := by
  obtain ⟨θp, hp⟩ := exists_rationalProductCompactType ε₁ ε₂ h₁ h₂ τ σ
  letI := productRationalTensor τ.action σ.action
  letI := θp.action
  obtain ⟨F, hF⟩ := hp
  have hprod : θp.Occurs (productRationalTensor d₁ d₂) :=
    (occurs_productRationalTensor_iff ε₁ ε₂ h₁ h₂ τ σ θp F hF d₁ d₂).mpr ⟨hτ, hσ⟩
  have htarget : θp.Occurs (corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom d) :=
    (compactType_occurs_bijective_rationalHom_iff _ _ E hE θp).mp hprod
  let θ := corestrictCompactType φ.symm.toBialgHom.toCoalgHom φ.symm.injective θp
  have ho : θ.Occurs d := by
    have ht := (compactType_occurs_corestrict_iff φ.symm.toBialgHom.toCoalgHom
      φ.symm.injective θp (corestrictRationalComodule (C := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom d)).mpr htarget
    simpa only [corestrictRationalComodule_equiv_cancel] using ht
  refine ⟨θ, ho, F.toLinearMap, hF, ?_⟩
  letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := ℂ ⊗[ℝ] A₀)
    φ.symm.toBialgHom.toCoalgHom (productRationalTensor τ.action σ.action)
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (Fin θp.dim → ℂ) :=
    corestrictRationalComodule (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := ℂ ⊗[ℝ] A₀)
      φ.symm.toBialgHom.toCoalgHom θp.action
  exact (corestrictHom φ.symm.toBialgHom.toCoalgHom F).map_coact

end ClassicalFPP.SectionFour
