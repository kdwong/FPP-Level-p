import ClassicalFPP.ProductRationalNeighbors

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

section FirstLevel

variable {A g U : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} [AddCommGroup U] [Module ℂ U]

/-- The full rational isotypic spaces of the lowest compact types and their neighbors. -/
def rationalFirstNoncompactLevel (D : CompactWeightData P)
    (c : RationalRepresentation A U) : Submodule ℂ U :=
  ⨆ σ : CompactType A, ⨆ (_ : ∃ τ, D.IsLowest c τ ∧
    (σ = τ ∨ D.IsNeighbor τ σ)), σ.isotypic c

/-- This is the original first noncompact level when the rational action comes
from a Harish--Chandra module. -/
theorem firstNoncompactLevel_eq_rational (X : HarishChandraAction P U) (D : CompactWeightData P) :
    X.firstNoncompactLevel D = rationalFirstNoncompactLevel D X.compactAction := rfl

private theorem rational_isotypic_le_first (D : CompactWeightData P)
    (c : RationalRepresentation A U) {τ σ : CompactType A}
    (hτ : D.IsLowest c τ) (hσ : σ = τ ∨ D.IsNeighbor τ σ) :
    σ.isotypic c ≤ rationalFirstNoncompactLevel D c :=
  le_iSup_of_le σ (le_iSup_of_le ⟨τ, hτ, hσ⟩ le_rfl)

end FirstLevel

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
/-- Tensoring a first-level vector with any vector in a lowest isotypic space
of the second factor gives a vector in the original product first level. -/
theorem tmul_mem_rationalFirstNoncompactLevel_left {τ₂ : CompactType A₂}
    (hτ₂ : D₂.IsLowest c₂ τ₂) {u : U} {v : V}
    (hu : u ∈ rationalFirstNoncompactLevel D₁ c₁) (hv : v ∈ τ₂.isotypic c₂) :
    u ⊗ₜ[ℂ] v ∈ rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb) (productRationalTensor c₁ c₂) := by
  let D := productCompactWeightData D₁ D₂ ha hb
  let c := productRationalTensor c₁ c₂
  have hle : rationalFirstNoncompactLevel D₁ c₁ ≤
      (rationalFirstNoncompactLevel D c).comap ((TensorProduct.mk ℂ U V).flip v) := by
    refine iSup_le fun σ₁ => iSup_le fun ⟨τ₁, hτ₁, hrel⟩ => ?_
    intro x hx
    change x ⊗ₜ[ℂ] v ∈ rationalFirstNoncompactLevel D c
    obtain ⟨τ, Fτ, hFτ⟩ :=
      exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ₁ τ₂
    have hlow := (isLowest_productRationalTensor_iff ε₁ ε₂ h₁ h₂
      D₁ D₂ ha hb c₁ c₂ τ₁ τ₂ τ Fτ hFτ).mpr ⟨hτ₁, hτ₂⟩
    rcases hrel with rfl | hn
    · exact rational_isotypic_le_first D c hlow (Or.inl rfl)
        (tmul_mem_rational_isotypic_product ε₁ ε₂ h₁ h₂ σ₁ τ₂ τ Fτ hFτ c₁ c₂ hx hv)
    · obtain ⟨σ, Fσ, hFσ⟩ :=
        exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ σ₁ τ₂
      have hneighbor := isNeighbor_productRationalTensor_left ε₁ ε₂ h₁ h₂
        D₁ D₂ ha hb τ₁ σ₁ τ₂ τ σ Fτ hFτ Fσ hFσ hn
      exact rational_isotypic_le_first D c hlow (Or.inr hneighbor)
        (tmul_mem_rational_isotypic_product ε₁ ε₂ h₁ h₂ σ₁ τ₂ σ Fσ hFσ c₁ c₂ hx hv)
  exact hle hu

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The corresponding original first-level inclusion for the second factor. -/
theorem tmul_mem_rationalFirstNoncompactLevel_right {τ₁ : CompactType A₁}
    (hτ₁ : D₁.IsLowest c₁ τ₁) {u : U} {v : V}
    (hu : u ∈ τ₁.isotypic c₁) (hv : v ∈ rationalFirstNoncompactLevel D₂ c₂) :
    u ⊗ₜ[ℂ] v ∈ rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb) (productRationalTensor c₁ c₂) := by
  let D := productCompactWeightData D₁ D₂ ha hb
  let c := productRationalTensor c₁ c₂
  have hle : rationalFirstNoncompactLevel D₂ c₂ ≤
      (rationalFirstNoncompactLevel D c).comap (TensorProduct.mk ℂ U V u) := by
    refine iSup_le fun σ₂ => iSup_le fun ⟨τ₂, hτ₂, hrel⟩ => ?_
    intro y hy
    change u ⊗ₜ[ℂ] y ∈ rationalFirstNoncompactLevel D c
    obtain ⟨τ, Fτ, hFτ⟩ :=
      exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ₁ τ₂
    have hlow := (isLowest_productRationalTensor_iff ε₁ ε₂ h₁ h₂
      D₁ D₂ ha hb c₁ c₂ τ₁ τ₂ τ Fτ hFτ).mpr ⟨hτ₁, hτ₂⟩
    rcases hrel with rfl | hn
    · exact rational_isotypic_le_first D c hlow (Or.inl rfl)
        (tmul_mem_rational_isotypic_product ε₁ ε₂ h₁ h₂ τ₁ σ₂ τ Fτ hFτ c₁ c₂ hu hy)
    · obtain ⟨σ, Fσ, hFσ⟩ :=
        exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ₁ σ₂
      have hneighbor := isNeighbor_productRationalTensor_right ε₁ ε₂ h₁ h₂
        D₁ D₂ ha hb τ₁ τ₂ σ₂ τ σ Fτ hFτ Fσ hFσ hn
      exact rational_isotypic_le_first D c hlow (Or.inr hneighbor)
        (tmul_mem_rational_isotypic_product ε₁ ε₂ h₁ h₂ τ₁ σ₂ σ Fσ hFσ c₁ c₂ hu hy)
  exact hle hv

end ClassicalFPP
