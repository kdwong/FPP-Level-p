import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

/-! Restriction of an external tensor product along its actual coordinate maps. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u
variable {A₁ A₂ B C : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Restriction of the actual external tensor representation is the
tensor product of restrictions along the two factor homomorphisms. -/
theorem corestrict_transportedProductRationalTensor
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ V)
    (f : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] B) (g : B →ₐc[ℂ] C) :
    corestrictRationalComodule g.toCoalgHom (transportedProductRationalTensor d₁ d₂ f) =
      (letI := corestrictRationalComodule
          (g.comp (f.comp (productCoordinateInl A₁ A₂))).toCoalgHom d₁
       letI := corestrictRationalComodule
          (g.comp (f.comp (productCoordinateInr A₁ A₂))).toCoalgHom d₂
       tensor ℂ C U V) := by
  change corestrictRationalComodule g.toCoalgHom
    (corestrictRationalComodule f.toCoalgHom (productRationalTensor d₁ d₂)) = _
  rw [corestrictRationalComodule_comp]
  rw [productRationalTensor]
  have h₁ : pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₁ (productCoordinateInl A₁ A₂) =
      corestrictRationalComodule (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInl A₁ A₂).toCoalgHom d₁ := by
    unfold pushCoaction corestrictRationalComodule
    rfl
  have h₂ : pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₂ (productCoordinateInr A₁ A₂) =
      corestrictRationalComodule (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInr A₁ A₂).toCoalgHom d₂ := by
    unfold pushCoaction corestrictRationalComodule
    rfl
  rw [h₁, h₂, corestrict_tensor_eq, corestrictRationalComodule_comp,
    corestrictRationalComodule_comp]

end ClassicalFPP.SectionFour
