import AlgebraicFPP.Symplectic.SplitSelectedSeries
import AlgebraicFPP.UnitarySelectionUnique
import AlgebraicFPP.UnitaryStandardTheorems
import ClassicalFPP.SectionFourContentLevelUnitaryRealization

/-! Identification of a selected signed-level factor by its actual inducing series and prescribed lowest type. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


open LevelRefinement

open Langlands.HarishChandra
open scoped OriginalCompactLeviRealPoints
variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "s" => F ∘ signedContent μ
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hm ho hs

variable (X : HC.{0} (splitSymplecticPresentation n).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra n))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData n).IsLowest
    (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "I₂" => contentTransformBottomLayerInput n μ hμ F hm ho hs X δ hX hδ hweight

local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "T₂" => ContentTransformSelectedLeviFactors n μ hμ F hm ho hs
    (C₂) X (I₂) h23 a ha
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "Ξ" => originalNativeFullWeightBasis n


theorem contentLevelUnitaryRealization_of_classification
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X)
    (hH : H.Nondegenerate)
    (Ψ : (Λ))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n μ hμ).centralCharacter Ψ))
    (hΨ : ∀ i, ((Ξ).repr Ψ i).im = 0)
    (W : T₂) (hU : ContentLevelUnitaryTheorems (s) a ha) :
    Nonempty (ContentLevelUnitaryRealization (s) a ha μ W.Y) := by
  obtain ⟨U⟩ := hU
  have hl := contentTransformSelectedLevi_prescribed_unitary_lowest
    n μ hμ F hm ho hs (C₂) X (I₂) h23 a ha rfl W U.unitary
    (fun ν hν ↦ by
      rw [← contentLocalNativeUnitaryMatrixCoordinates_compact (s) a ha U.unitary U.conjugation_eq]
      exact U.standard.1.1 ν hν)
    (contentLocalTwistedWeight_dominantIntegral (s) a ha μ hμ)
  have hγ : U.unitary.conjugation.coordinate =
      CoordinateConjugation.complexification (compactLeviCoordinateAlgebra m (s₁)) := by
    rw [U.conjugation_eq] <;> rfl
  obtain ⟨d,hd,hw,hmemb⟩ := selected_induced_datum μ hμ F hm ho hs a ha δ hX hδ hweight h23
    (contentLocalNativeUnitaryMatrixCoordinates_lie (s) a ha U.unitary U.conjugation_eq)
    U.standard hγ H hH Ψ hχ hΨ W
  rw [hw] at hl
  obtain ⟨iso⟩ := UnitaryMatrixCoordinates.selected_of_standard U.standard hd
    W.Y_irreducible hmemb hl
  exact ⟨⟨U.unitary,U.conjugation_eq,U.standard,
    UnitaryMatrixCoordinates.theorem31_of_standard U.standard,
    UnitaryMatrixCoordinates.theorem32_of_standard U.standard,
    d,hd,hw,iso⟩⟩

end ClassicalFPP.SectionFour
