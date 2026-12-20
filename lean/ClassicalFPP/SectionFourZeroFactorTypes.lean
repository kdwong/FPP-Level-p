import ClassicalFPP.SectionFourZeroFactorAxes
import ClassicalFPP.SectionFourProductFirstHighest
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourGradedHighestCriterion

/-! The two prescribed compact types in the actual zero/nonzero factorization. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The compact Hopf equivalence separating all nonzero axes from the
zero-content symplectic factor. -/
def zeroContentProductComplexHopfEquiv {n : ℕ} (c : Fin n → ℝ) :=
  compactLeviProductComplexHopfEquiv c (zeroContentProductAxes c)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))

theorem zeroContentProductComplexHopfEquiv_matrix {n : ℕ} (c : Fin n → ℝ) :
    originalCompactProductMatrixComparison n c (zeroContentProductAxes c)
      (zeroContentProductComplexHopfEquiv c) :=
  compactLeviProductComplexHopfEquiv_matrix c (zeroContentProductAxes c) _

section AdaptedGrading

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "e" => zeroContentProductAxes c
local notation "p" => (nonzeroContentIndexSet c).card
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Φ" => zeroContentProductComplexHopfEquiv c

/-- Decomposition of the specified occurring original compact type
gives occurring types and the precisely restricted highest vectors in
both actual factors. No factor occurrence or highestness is assumed. -/
theorem originalAdapted_zeroFactor_prescribed_types
    {U W V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ W)
    (ρ : RationalRepresentation A₀ V)
    (E : letI := productRationalTensor d₁ d₂
      letI := corestrictRationalComodule («C» := ℂ ⊗[ℝ] A₀) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (Φ).toBialgHom.toCoalgHom ρ
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] W) V)
    (hE : Function.Bijective E)
    (θ : LeviCompactType (ℂ ⊗[ℝ] A₀)) (ξ : C.Weight)
    (hθ : C.IsLeviHighestWeight θ ξ) (ho : θ.Occurs ρ) :
    ∃ (τ : CompactType A₁) (σ : CompactType A₂), τ.Occurs d₁ ∧ σ.Occurs d₂ ∧
      (∃ u, OriginalNativeMatrixHighestVector (c₁) τ.action
        (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inl) u) ∧
      ∃ w, OriginalNativeMatrixHighestVector (c₂) σ.action
        (originalNativeCompactWeightCoordinates n ξ ∘ (e).symm ∘ Sum.inr) w := by
  let θc : CompactType A₀ := ⟨θ.dim, θ.action, θ.simple⟩
  let ε₁ := compactLeviRealPointHom p (c₁)
  let ε₂ := compactLeviRealPointHom r (c₂)
  have h₁ := compactLeviRealPointHom_separating p (c₁)
  have h₂ := compactLeviRealPointHom_separating r (c₂)
  obtain ⟨τ, σ, hprod, F, hF, hco⟩ :=
    originalCompactType_product_decomposition (Φ) ε₁ ε₂ h₁ h₂ θc
  obtain ⟨hτ, hσ⟩ := originalCompactType_product_factor_occurrences
    (Φ) ε₁ ε₂ h₁ h₂ θc τ σ hprod d₁ d₂ ρ E hE ho
  obtain ⟨v, hv⟩ := originalAdaptedCartan_native_matrix_of_highest n μ hμ c hc hadapt C θ ξ hθ
  have hsep : ∀ i j, c ((e).symm (.inl i)) ≠ c ((e).symm (.inr j)) :=
    fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)
  exact ⟨τ, σ, hτ, hσ,
    originalCompactProduct_first_highest c (e) (Φ) (zeroContentProductComplexHopfEquiv_matrix c)
      hsep (zeroContentProductAxes_nonzero_mono c) τ σ θc
      (originalNativeCompactWeightCoordinates n ξ) F hF hco v hv,
    originalCompactProduct_spectator_highest c (e) (Φ) (zeroContentProductComplexHopfEquiv_matrix c)
      hsep (zeroContentProductAxes_zero_mono c) τ σ θc
      (originalNativeCompactWeightCoordinates n ξ) F hF hco v hv⟩

end AdaptedGrading

/-- The prescribed types of the original signed-content Levi are the
specialization to its actual signed-content grading. -/
abbrev originalContent_zeroFactor_prescribed_types
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc)) :=
  @originalAdapted_zeroFactor_prescribed_types n μ hμ (signedContent μ) hc
    (originalContentGrading_adapted n μ hμ) C

end ClassicalFPP.SectionFour
