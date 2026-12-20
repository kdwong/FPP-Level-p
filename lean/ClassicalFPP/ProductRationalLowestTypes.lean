import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.ProductRationalHighestWeights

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
  {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
  (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)

include ε₁ ε₂ h₁ h₂

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original rational lowest types of a product are precisely pairs
of factor lowest types, with all highest weights and all ties retained. -/
theorem isLowest_productRationalTensor_iff
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) (τ : CompactType (A₁ ⊗[ℝ] A₂))
    (F : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hF : Function.Bijective F) :
    (productCompactWeightData D₁ D₂ ha hb).IsLowest (productRationalTensor c₁ c₂) τ ↔
      D₁.IsLowest c₁ τ₁ ∧ D₂.IsLowest c₂ τ₂ := by
  let D := productCompactWeightData D₁ D₂ ha hb
  let W := productCompactWeightEquiv P Q D₁.h D₂.h
  have ho := occurs_productRationalTensor_iff (U := U) (V := V) ε₁ ε₂ h₁ h₂
  have hh := isHighestWeight_productRationalTensor_iff D₁ D₂ ha hb
  have hc (μ : Module.Dual ℂ D₁.h) (ν : Module.Dual ℂ D₂.h) :
      D.cost (W (μ, ν)) = a * D₁.cost μ + b * D₂.cost ν :=
    productCompactWeightData_cost D₁ D₂ ha hb (μ, ν)
  constructor
  · rintro ⟨hτ, χ, hχ, hm⟩
    obtain ⟨⟨μ, ν⟩, he⟩ := W.surjective χ
    have hp := (ho τ₁ τ₂ τ F hF c₁ c₂).mp hτ
    have hw := (hh τ₁ τ₂ τ F hF μ ν).mp (he.symm ▸ hχ)
    have hχc : D.cost χ = a * D₁.cost μ + b * D₂.cost ν :=
      (congrArg D.cost he).symm.trans (hc μ ν)
    refine ⟨⟨hp.1, μ, hw.1, ?_⟩, ⟨hp.2, ν, hw.2, ?_⟩⟩
    · intro σ₁ α hσ₁ hα
      obtain ⟨σ, Fσ, hFσ⟩ :=
        exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ σ₁ τ₂
      have hσ := (ho σ₁ τ₂ σ Fσ hFσ c₁ c₂).mpr ⟨hσ₁, hp.2⟩
      have hhigh := (hh σ₁ τ₂ σ Fσ hFσ α ν).mpr ⟨hα, hw.2⟩
      have hle : a * D₁.cost μ + b * D₂.cost ν ≤ a * D₁.cost α + b * D₂.cost ν := calc
        _ = D.cost χ := hχc.symm
        _ ≤ D.cost (W (α, ν)) := hm σ (W (α, ν)) hσ hhigh
        _ = _ := hc α ν
      exact le_of_mul_le_mul_left ((add_le_add_iff_right (b * D₂.cost ν)).mp hle) ha
    · intro σ₂ β hσ₂ hβ
      obtain ⟨σ, Fσ, hFσ⟩ :=
        exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ₁ σ₂
      have hσ := (ho τ₁ σ₂ σ Fσ hFσ c₁ c₂).mpr ⟨hp.1, hσ₂⟩
      have hhigh := (hh τ₁ σ₂ σ Fσ hFσ μ β).mpr ⟨hw.1, hβ⟩
      have hle : a * D₁.cost μ + b * D₂.cost ν ≤ a * D₁.cost μ + b * D₂.cost β := calc
        _ = D.cost χ := hχc.symm
        _ ≤ D.cost (W (μ, β)) := hm σ (W (μ, β)) hσ hhigh
        _ = _ := hc μ β
      exact le_of_mul_le_mul_left ((add_le_add_iff_left (a * D₁.cost μ)).mp hle) hb
  · rintro ⟨⟨hτ₁, μ, hμ, hm₁⟩, ⟨hτ₂, ν, hν, hm₂⟩⟩
    refine ⟨(ho τ₁ τ₂ τ F hF c₁ c₂).mpr ⟨hτ₁, hτ₂⟩, W (μ, ν),
      (hh τ₁ τ₂ τ F hF μ ν).mpr ⟨hμ, hν⟩, ?_⟩
    intro σ χ hσ hχ
    obtain ⟨σ₁, σ₂, Fσ, hFσ⟩ :=
      productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ σ
    obtain ⟨⟨α, β⟩, he⟩ := W.surjective χ
    have hp := (ho σ₁ σ₂ σ Fσ hFσ c₁ c₂).mp hσ
    have hw := (hh σ₁ σ₂ σ Fσ hFσ α β).mp (he.symm ▸ hχ)
    calc
      D.cost (W (μ, ν)) = a * D₁.cost μ + b * D₂.cost ν := hc μ ν
      _ ≤ a * D₁.cost α + b * D₂.cost β :=
        add_le_add (mul_le_mul_of_nonneg_left (hm₁ σ₁ α hp.1 hw.1) ha.le)
          (mul_le_mul_of_nonneg_left (hm₂ σ₂ β hp.2 hw.2) hb.le)
      _ = D.cost (W (α, β)) := (hc α β).symm
      _ = D.cost χ := congrArg D.cost he

end ClassicalFPP
