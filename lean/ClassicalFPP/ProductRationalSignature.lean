import ClassicalFPP.ProductRationalFirstLevel
import ClassicalFPP.HarishChandraForms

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
  (f : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
  (B : (U ⊗[ℂ] V) →ₗ⋆[ℂ] (U ⊗[ℂ] V) →ₗ[ℂ] ℂ)
  (hB : ∀ u v, B (u ⊗ₜ[ℂ] v) (u ⊗ₜ[ℂ] v) = f u u * q v v)

include ε₁ ε₂ h₁ h₂ ha hb hB

/-- Opposite signs in the first factor persist on the original product first level. -/
theorem indefinite_rationalFirstNoncompactLevel_left (hq : q.IsSymm)
    (hf : IndefiniteOn f (rationalFirstNoncompactLevel D₁ c₁))
    {τ₂ : CompactType A₂} (hτ₂ : D₂.IsLowest c₂ τ₂)
    (hnd : (q.domRestrict₁₂ (τ₂.isotypic c₂) (τ₂.isotypic c₂)).Nondegenerate) :
    IndefiniteOn B (rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb) (productRationalTensor c₁ c₂)) := by
  let := τ₂.isotypic_nontrivial_of_occurs c₂ hτ₂.1
  obtain ⟨v, hv, hv₀⟩ := exists_nonisotropic_in_submodule q _
    (Submodule.nontrivial_iff_ne_bot.mp inferInstance) hnd
  apply indefiniteOn_of_tensor_diagonal f q B hq hB hf v hv₀
  exact fun u hu => tmul_mem_rationalFirstNoncompactLevel_left ε₁ ε₂ h₁ h₂
    D₁ D₂ ha hb c₁ c₂ hτ₂ hu hv

/-- Opposite signs in the second factor persist on the original product first level. -/
theorem indefinite_rationalFirstNoncompactLevel_right (hf : f.IsSymm)
    (hq : IndefiniteOn q (rationalFirstNoncompactLevel D₂ c₂))
    {τ₁ : CompactType A₁} (hτ₁ : D₁.IsLowest c₁ τ₁)
    (hnd : (f.domRestrict₁₂ (τ₁.isotypic c₁) (τ₁.isotypic c₁)).Nondegenerate) :
    IndefiniteOn B (rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb) (productRationalTensor c₁ c₂)) := by
  let := τ₁.isotypic_nontrivial_of_occurs c₁ hτ₁.1
  obtain ⟨u, hu, hu₀⟩ := exists_nonisotropic_in_submodule f _
    (Submodule.nontrivial_iff_ne_bot.mp inferInstance) hnd
  apply indefiniteOn_of_tensor_diagonal_right f q B hf hB hq u hu₀
  exact fun v hv => tmul_mem_rationalFirstNoncompactLevel_right ε₁ ε₂ h₁ h₂
    D₁ D₂ ha hb c₁ c₂ hτ₁ hu hv

end ClassicalFPP
