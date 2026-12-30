import AlgebraicFPP.Symplectic.LeviTensorLinearMap
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourContentTransformPositivity
import ClassicalFPP.SectionFourFactorFormNormalization

/-! A common sign normalization for all dominant lowest product types. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (contentTransformParabolic n μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
  (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv c a ha
local notation "ζ" => contentTransformTwistedWeight n μ hμ F hmono hodd hs C
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs C X I h23 a ha

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

/-- One reciprocal sign normalization makes the first factor positive
on every dominant lowest product type with the fixed spectator type. -/
theorem contentTransformFactors_normalize_lowest_products
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation n) (originalNativeCompactWeightData n) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (S : Factors) (σ : CompactType A₂) (hσ : σ.Occurs S.W.coaction) :
    ∃ ε : ℝ, ∃ hε : ε ≠ 0, (ε = 1 ∨ ε = -1) ∧
      ∀ (ν : Fin n → ℤ), Antitone ν →
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ →
        C.IsLeviLowest (T) (originalContentLocalProductLeviType c a ha θ) (ζ ν) →
        ∀ y ∈ τ.isotypic S.Y.coaction, y ≠ 0 →
          0 < ((S.realScale ε hε).HY.toForm y y).re := by
  refine Exists.elim (contentTransform_twisted_lowest_positive_scale
    n μ hμ F hmono hodd hs C X I h23 H hH hpos S.b S.b_nondegenerate) fun α hscale ↦ ?_
  have hα := hscale.1
  have hαpos := hscale.2
  refine Exists.elim (Representations.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
    (compactLeviRealPointHom r (c₂)) (compactLeviRealPointHom_separating r (c₂))
    (fun k ↦ compactLeviRealPointHom_fixed r (c₂) k) S.HW
    (continuous_compactLeviRealPointHom_evaluation r (c₂)) S.W_irreducible S.HW_ne_zero σ hσ) fun w hw ↦ ?_
  refine Exists.elim (tensorFactor_common_positive_sign
    S.tensorLinearMap S.tensorLinearMap_bijective.1 S.HY.toForm S.HW.toForm S.b.toForm
    (fun u v ↦ S.tensorLinearMap_form u u v v) α hα (pairFormRealScale S.HW α).hermitian
    (σ.isotypic S.W.coaction) w hw.1 hw.2) fun ε hsigned ↦ ?_
  refine ⟨ε, hsigned.1, hsigned.2.1, ?_⟩
  intro ν hν τ θ hθ hlow
  exact hsigned.2.2 (τ.isotypic S.Y.coaction)
    ((originalContentLocalProductLeviType c a ha θ).isotypic (T).coaction)
    (fun u hu v hv ↦ contentTransformSelectedLevi_product_tmul_mem n μ hμ F hmono hodd hs C X I h23 a ha S τ σ θ hθ hu hv)
    (hαpos ν hν _ hlow)

end ClassicalFPP.SectionFour
