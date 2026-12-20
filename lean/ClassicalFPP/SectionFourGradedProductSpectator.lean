import ClassicalFPP.SectionFourGradedHighestCriterion
import ClassicalFPP.SectionFourOriginalProductHighestFactors

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct BigOperators Classical

set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c ∘ (Axes).symm ∘ Sum.inl)
local notation "A₂" => compactLeviCoordinateAlgebra r (c ∘ (Axes).symm ∘ Sum.inr)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha

/-- The spectator compact type is taken from the specified occurring
original compact Levi type. Its occurrence and its highest vector with
the precisely restricted original weight are both consequences. -/
theorem originalAdaptedLocal_prescribed_spectator
    {G K U W V : Type} [Group G] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (ρ : RationalRepresentation A₀ V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule («C» := ℂ ⊗[ℝ] A₀) («D» := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V)
    (hE : Function.Bijective E)
    (θ : LeviCompactType (ℂ ⊗[ℝ] A₀)) (ξ : C.Weight)
    (hθ : C.IsLeviHighestWeight θ ξ) (hocc : θ.Occurs ρ) :
    ∃ (τ : CompactType A₁) (σ : CompactType A₂),
      IsRationalProductCompactType τ σ
        (corestrictCompactType (Φ).toBialgHom.toCoalgHom (Φ).injective
          ⟨θ.dim, θ.action, θ.simple⟩) ∧
      τ.Occurs d₁ ∧ σ.Occurs d₂ ∧
      (∃ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
        Function.Bijective F ∧
        (TensorProduct.map F LinearMap.id).comp
          (transportedProductRationalTensor τ.action σ.action (Φ).symm.toBialgHom).coact =
            θ.action.coact.comp F) ∧
      ∃ w : Fin σ.dim → ℂ,
        OriginalNativeMatrixHighestVector (c ∘ (Axes).symm ∘ Sum.inr) σ.action
          (originalNativeCompactWeightCoordinates n ξ ∘ (Axes).symm ∘ Sum.inr) w := by
  let θc : CompactType A₀ := ⟨θ.dim, θ.action, θ.simple⟩
  obtain ⟨τ, σ, htype, F, hF, hco⟩ :=
    originalCompactType_product_decomposition (Φ) ε₁ ε₂ hε₁ hε₂ θc
  have hoc : θc.Occurs ρ := hocc
  obtain ⟨hτ, hσ⟩ := originalCompactType_product_factor_occurrences
    (Φ) ε₁ ε₂ hε₁ hε₂ θc τ σ htype d₁ d₂ ρ E hE hoc
  obtain ⟨v, hv⟩ := originalAdaptedCartan_native_matrix_of_highest n μ hμ c hc hadapt C θ ξ hθ
  have hs : ∀ (i : Fin (p + q)) (j : Fin r),
      c ((Axes).symm (.inl i)) ≠ c ((Axes).symm (.inr j)) := by
    intro i j he
    exact contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs he)
  obtain ⟨w, hw⟩ := originalCompactProduct_spectator_highest c (Axes) (Φ)
    (contentLocalProductComplexHopfEquiv_matrix c a ha) hs
    (contentLocalProductAxes_complement_mono c a ha) τ σ θc
    (originalNativeCompactWeightCoordinates n ξ) F hF hco v hv
  exact ⟨τ, σ, htype, hτ, hσ, ⟨F, hF, hco⟩, w, hw⟩

end ClassicalFPP.SectionFour
