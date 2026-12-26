import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.TensorTrivialFactor

/-! Removing a trivial one-dimensional factor from an original rational product type. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

universe u

/-- A rational product type with trivial one-dimensional first factor is
equivalent to its second factor, for every point of the original product. -/
theorem rationalProductCompactType_trivial_left
    {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    (τ : CompactType A₁) (η : CompactType A₂) (δ : CompactType (A₁ ⊗[ℝ] A₂))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ)
    (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] ℂ)
    (he : ∀ (p : (ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ) (u : Fin τ.dim → ℂ), e (atPoint p τ.action u) = e u) :
    ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
      ∀ (p : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) (w : Fin δ.dim → ℂ),
        E (atPoint p δ.action w) =
          atPoint (p.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (E w) := by
  letI := productRationalTensor τ.action η.action
  letI := δ.action
  obtain ⟨F, hF⟩ := hprod
  let L := LinearEquiv.ofBijective F.toLinearMap hF
  apply tensor_trivial_factor_equiv L e
    (fun p ↦ atPoint (p.comp (productCoordinateInl A₁ A₂).toAlgHom) τ.action)
    (fun p ↦ atPoint (p.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action)
    (fun p ↦ atPoint p δ.action)
  · intro p u
    exact he _ u
  · intro p u v
    exact (atPoint_natural p F.toLinearMap F.map_coact (u ⊗ₜ[ℂ] v)).trans
      (congrArg F (productRationalTensor_atPoint τ.action η.action p u v))

end ClassicalFPP
