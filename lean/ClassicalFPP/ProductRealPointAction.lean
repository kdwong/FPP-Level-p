import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ComplexPointHom

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

/-- The identity real point acts as the identity on a rational representation. -/
theorem atPoint_complexPoint_one {A U : Type*} [CommRing A] [HopfAlgebra ℝ A]
    [AddCommGroup U] [Module ℂ U] (c : RationalRepresentation A U) (u : U) :
    atPoint (complexPoint A (1 : WithConv (A →ₐ[ℝ] ℝ)).ofConv) c u = u := by
  change pointRepresentation c (complexPointHom A 1) u = u
  rw [(complexPointHom A).map_one, (pointRepresentation c).map_one]
  rfl

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] {U V : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The original rational tensor action at a product of arbitrary real points. -/
theorem productRationalTensor_atRealPoints
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (p : A₁ →ₐ[ℝ] ℝ) (q : A₂ →ₐ[ℝ] ℝ) (u : U) (v : V) :
    atPoint (complexPoint (A₁ ⊗[ℝ] A₂)
      (Algebra.TensorProduct.lift p q (fun _ _ => Commute.all ..)))
      (productRationalTensor c₁ c₂) (u ⊗ₜ[ℂ] v) =
      atPoint (complexPoint A₁ p) c₁ u ⊗ₜ[ℂ] atPoint (complexPoint A₂ q) c₂ v := by
  let ε₁ := complexPointHom A₁
  let ε₂ := complexPointHom A₂
  have hp := productPointHom_real A₁ A₂ ε₁ ε₂
    (fun k => k.ofConv) (fun l => l.ofConv) (fun _ => rfl) (fun _ => rfl)
    (toConv p) (toConv q)
  have ht := productRationalTensor_atPoint c₁ c₂
    (productPointHom A₁ A₂ ε₁ ε₂ (toConv p, toConv q)).ofConv u v
  rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
  simpa only [hp, ε₁, ε₂, complexPointHom_apply] using ht

end ClassicalFPP
