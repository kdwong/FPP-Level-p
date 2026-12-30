import AlgebraicFPP.Symplectic.SplitLevelSeries
import AlgebraicFPP.Symplectic.SplitBlockInputs
import AlgebraicFPP.Symplectic.SplitSelectedDatum
import AlgebraicFPP.UnitaryRealBlock

/-! The selected unitary factor belongs to the series prescribed by its actual lowest weight and real infinitesimal character. -/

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
local notation "s" => F ∘ signedContent μ
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hm ho hs

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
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
local notation "η" => contentLocalTwistedWeight s a μ
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "T₂" => ContentTransformSelectedLeviFactors n μ hμ F hm ho hs
    (C₂) X (I₂) h23 a ha
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "Ξ" => originalNativeFullWeightBasis n


theorem selected_induced_datum
    {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) (std : C.IsStandard)
    (hU : U.conjugation.coordinate =
      CoordinateConjugation.complexification (compactLeviCoordinateAlgebra m (s₁)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X)
    (hH : H.Nondegenerate)
    (Ψ : (Λ))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n μ hμ).centralCharacter Ψ))
    (hΨ : ∀ i, ((Ξ).repr Ψ i).im = 0)
    (W : T₂) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ (η) = d.lowestWeight ∧
      C.InInducedSeries d W.Y := by
  obtain ⟨d,Φ,hd,hw,hr,hlabel,hχ₁⟩ :=
    selected_level_datum μ hμ F hm ho hs a ha δ hX hδ hweight h23 Ψ hχ hΨ
  obtain ⟨A,D,_,_,_,_,B,hB⟩ := std.real_coordinates hd
  obtain ⟨T⟩ := selected_level_factors μ hμ F hm ho hs a ha δ hX hδ hweight h23 H hH
  obtain ⟨hA,hχ₂⟩ := level_block_inputs μ hμ F hm ho hs a ha δ hX hδ hweight h23 hC hd hw B T
    Φ hr hlabel hχ₁
  exact ⟨d,hd,hw,selected_level_series μ hμ F hm ho hs a ha δ hX hδ hweight h23 hC hd hw B
    hU hB W T hA hχ₂⟩

end LevelRefinement
end ClassicalFPP.SectionFour
