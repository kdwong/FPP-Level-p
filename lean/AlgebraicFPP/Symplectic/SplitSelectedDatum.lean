import AlgebraicFPP.Symplectic.SplitLevelCharacter
import AlgebraicFPP.Symplectic.SplitBlockDatum
import AlgebraicFPP.Symplectic.SplitRestoredSymmetry
import ClassicalFPP.SectionFourContentTransformAmbientSpectrum

/-! A labelled block datum from the actual fine and intermediate choices of Theorem 2.3. -/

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


namespace LevelRefinement

open Langlands.HarishChandra
open scoped OriginalCompactLeviRealPoints
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "G" => refineLevel F a
local notation "gm" => monotone hm a
local notation "go" => odd ho a
local notation "ht" => refine_ne_zero μ F ho hs a ha
local notation "s" => F ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  (δ : CompactType (compactSymplecticCoordinateAlgebra n))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData n).IsLowest
    (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "I₁" => contentTransformBottomLayerInput n μ hμ G gm go ht X δ hX hδ hweight
local notation "Z₁" => (I₁).selectedLevi h23

local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "Ξ" => originalNativeFullWeightBasis n
local notation "σ" => signedLevelIndex (s) a ha
open RealFineSupport

open private ClassicalFPP.SectionFour.contentTransform_input_ne_zero from
  ClassicalFPP.SectionFourContentTransformInput

theorem selected_level_datum (Ψ : (Λ))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n μ hμ).centralCharacter Ψ))
    (hΨ : ∀ i, ((Ξ).repr Ψ i).im = 0) :
    ∃ (d : UnitaryBlockDatum p q) (Φ : (Λ)), d.IsValid ∧ (η) = d.lowestWeight ∧
      (∀ i, ((Ξ).repr Φ i).im = 0) ∧
      d.LabelledCharacter (fun j ↦
        (signedPair (c) (fun i ↦ ((Ξ).repr Φ i).re) ((σ) j)).2 + (t₀)) ∧
      (R).HasLeviInfinitesimalCharacter (Z₁).inducing
        (@Sub.sub (Λ) inferInstance Φ (R).rhoU) := by
  have hc := ClassicalFPP.SectionFour.contentTransform_input_ne_zero n μ F ho hs
  let I := contentTransformBottomLayerInput n μ hμ id monotone_id (fun _ ↦ rfl)
    hc X δ hX hδ hweight
  let Z := I.selectedLevi h23
  let Φ : (Λ) := @Add.add (Λ) inferInstance Z.parameter (originalContentParabolic n μ hμ hc).rhoU
  have hr : ∀ i, ((Ξ).repr Φ i).im = 0 :=
    (contentTransform_selected_real_absoluteSpectrum n μ hμ id monotone_id (fun _ ↦ rfl)
      hc X I h23 hX Ψ hχ hΨ).1
  obtain ⟨d,hd,hw,hlabel⟩ := signed_level_datum μ hμ F hm ho a ha
    (fun i ↦ ((Ξ).repr Φ i).re) (selected_signed_symmetry μ hμ hc Z)
  exact ⟨d,Φ,hd,hw,hr,hlabel,selected_level_character μ hμ F hm ho hs a ha δ hX hδ hweight h23 hc Z⟩

end LevelRefinement
end ClassicalFPP.SectionFour
