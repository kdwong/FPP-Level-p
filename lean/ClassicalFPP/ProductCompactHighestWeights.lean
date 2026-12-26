import ClassicalFPP.ProductRationalHighestWeights
import ClassicalFPP.ProductRationalCompactIsomorphisms

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  {G H : Type*} [Group G] [Group H]
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
  (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

include ε₁ ε₂ h₁ h₂

/-- Every rational product compact type has precisely the paired factor
highest weights for the original product compact weight data. -/
theorem productCompactType_highestWeights (τ : CompactType (A₁ ⊗[ℝ] A₂)) :
    ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂),
      ∀ (μ : Module.Dual ℂ D₁.h) (ν : Module.Dual ℂ D₂.h),
        (productCompactWeightData D₁ D₂ ha hb).IsHighestWeight τ
          (productCompactWeightEquiv P Q D₁.h D₂.h (μ, ν)) ↔
          D₁.IsHighestWeight τ₁ μ ∧ D₂.IsHighestWeight τ₂ ν := by
  obtain ⟨τ₁, τ₂, F, hF⟩ :=
    productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ
  exact ⟨τ₁, τ₂, fun μ ν =>
    isHighestWeight_productRationalTensor_iff D₁ D₂ ha hb τ₁ τ₂ τ F hF μ ν⟩

/-- Every pair of rational factor compact types is realized by a product
compact type with precisely its paired highest weights. -/
theorem exists_productCompactType_with_highestWeights
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) :
    ∃ τ : CompactType (A₁ ⊗[ℝ] A₂),
      ∀ (μ : Module.Dual ℂ D₁.h) (ν : Module.Dual ℂ D₂.h),
        (productCompactWeightData D₁ D₂ ha hb).IsHighestWeight τ
          (productCompactWeightEquiv P Q D₁.h D₂.h (μ, ν)) ↔
          D₁.IsHighestWeight τ₁ μ ∧ D₂.IsHighestWeight τ₂ ν := by
  obtain ⟨τ, F, hF⟩ :=
    exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ₁ τ₂
  exact ⟨τ, fun μ ν =>
    isHighestWeight_productRationalTensor_iff D₁ D₂ ha hb τ₁ τ₂ τ F hF μ ν⟩

end ClassicalFPP
