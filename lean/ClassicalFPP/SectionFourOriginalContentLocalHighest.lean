import ClassicalFPP.SectionFourOriginalProductHighestAssembly
import ClassicalFPP.SectionFourContentLeviProductCoordinates

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "E" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "c₂" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inr

/-- The actual compact product equivalence for the selected positive
content level and its entire complement. -/
def contentLocalProductComplexHopfEquiv :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra (p + q) (c₁) ⊗[ℝ]
        compactLeviCoordinateAlgebra r (c₂))) :=
  compactLeviProductComplexHopfEquiv c E (fun i j hij ↦
    contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij))

theorem contentLocalProductComplexHopfEquiv_matrix :
    originalCompactProductMatrixComparison n c E
      (contentLocalProductComplexHopfEquiv c a ha) := by
  exact compactLeviProductComplexHopfEquiv_matrix c E _

/-- The actual native unitary compact coordinates on the selected
factor, with its literal restricted original grading. -/
def contentLocalNativeUnitaryCompactCoordinates :
    UnitaryCompactCoordinates (compactLeviCoordinateAlgebra (p + q) (c₁)) p q :=
  originalGradingNativeUnitaryCompactCoordinates p q (c₁) a ha
    (contentLocalProductAxes_factor_grading c a ha)

section Original

variable (N : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin N) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin N) ℝ) :=
  isKilling_complexification
variable (μ : Fin N → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData N)
    (originalContentParabolic N μ hμ hc))

local notation "c₀" => signedContent μ
local notation "B₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra N (signedContent μ)

/-- A highest compact type of the actual selected unitary factor and a
specified spectator highest vector give the exact highest weight of the
actual original compact Levi tensor type. The canonical product map,
Cartan comparison and positive compact root comparison are all used
here; none is an additional hypothesis. -/
theorem originalContentCartan_contentLocal_unitary_highest (a : ℝ) (ha : 0 < a) :
    let e := contentLocalProductAxes c₀ a ha
    let φ := contentLocalProductComplexHopfEquiv c₀ a ha
    ∀ (τ : CompactType (compactLeviCoordinateAlgebra
      ((contentLevelIndexSet c₀ a).card + (contentLevelIndexSet c₀ (-a)).card)
        (c₀ ∘ e.symm ∘ Sum.inl)))
      (σ : CompactType (compactLeviCoordinateAlgebra (contentLocalComplementSet c₀ a).card
        (c₀ ∘ e.symm ∘ Sum.inr))) (θ : LeviCompactType B₀) (ξ : C.Weight)
      (ζ : UnitaryWeight (contentLevelIndexSet c₀ a).card (contentLevelIndexSet c₀ (-a)).card)
      (η : Fin (contentLocalComplementSet c₀ a).card → ℂ),
    (contentLocalNativeUnitaryCompactCoordinates c₀ a ha).HasHighestWeight τ ζ →
    (∀ i, originalNativeCompactWeightCoordinates N ξ (contentLevelIndex c₀ a i) = (ζ.top i : ℂ)) →
    (∀ j, originalNativeCompactWeightCoordinates N ξ (contentNegativeLevelIndex c₀ a j) = -(ζ.bottom j : ℂ)) →
    (∀ i, originalNativeCompactWeightCoordinates N ξ (e.symm (.inr i)) = η i) →
    ∀ w : Fin σ.dim → ℂ,
    OriginalNativeMatrixHighestVector (c₀ ∘ e.symm ∘ Sum.inr) σ.action η w →
    ∀ F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
    Function.Injective F →
    (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact =
        θ.action.coact.comp F → C.IsLeviHighestWeight θ ξ := by
  intro e φ τ σ θ ξ ζ η hζ htop hbottom hη w hw F hFinj hF
  obtain ⟨v, hv⟩ := exists_originalSignedBlockHighestVector_of_grading
    (contentLevelIndexSet c₀ a).card (contentLevelIndexSet c₀ (-a)).card
    (c₀ ∘ e.symm ∘ Sum.inl) a ha (contentLocalProductAxes_factor_grading c₀ a ha) τ ζ hζ
  apply originalContentCartan_contentLocal_product_highest N μ hμ hc C a ha
    φ (contentLocalProductComplexHopfEquiv_matrix c₀ a ha) τ σ θ ξ
    (unitaryNativeWeightRow ζ) η ?_ hη v w hv hw F hFinj hF
  intro i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    change originalNativeCompactWeightCoordinates N ξ
      ((contentLocalProductAxes c₀ a ha).symm (.inl (finSumFinEquiv (.inl j)))) = _
    rw [contentLocalProductAxes_top]
    simpa only [unitaryNativeWeightRow, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl] using htop j
  | inr j =>
    change originalNativeCompactWeightCoordinates N ξ
      ((contentLocalProductAxes c₀ a ha).symm (.inl (finSumFinEquiv (.inr j)))) = _
    rw [contentLocalProductAxes_bottom]
    simpa only [unitaryNativeWeightRow, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inr] using hbottom j

end Original
end ClassicalFPP.SectionFour
