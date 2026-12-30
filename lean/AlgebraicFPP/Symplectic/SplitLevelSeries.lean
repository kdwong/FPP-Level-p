import AlgebraicFPP.Symplectic.SplitBlockSection
import AlgebraicFPP.Symplectic.SplitLevelLift
import AlgebraicFPP.Symplectic.TwistedTensorInduction
import AlgebraicFPP.Symplectic.SplitTwistTrace

/-! Induction in stages for the selected unitary module from the
angular constituent on the finer pair of rows. -/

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
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hs
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hm ho hs

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  (δ : CompactType (compactSymplecticCoordinateAlgebra n))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData n).IsLowest
    (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
  (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "I₁" => contentTransformBottomLayerInput n μ hμ G gm go ht X δ hX hδ hweight
local notation "I₂" => contentTransformBottomLayerInput n μ hμ F hm ho hs X δ hX hδ hweight
local notation "Z₁" => (I₁).selectedLevi h23
local notation "Z₂" => (I₂).selectedLevi h23

local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie m (s₁)
local notation "J" => contentLeviProductLieEquiv s (e) (contentLocalProductAxes_abs_disjoint s a ha)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "P" => originalGradedLeviPair m (s₁)
local notation "P₂" => originalGradedLeviPair r (s₂)
local notation "habs" => refined_separate c F ho a ha
local notation "hsep" => fun i k he ↦ (habs) i k (congrArg abs he)
local notation "T₁" => LeviTensorFactors (t) (e) (hsep)
    ((R).leviPairConjugation (C₁).realAdjoint) (Z₁).inducing
local notation "T₂" => ContentTransformSelectedLeviFactors n μ hμ F hm ho hs
    (C₂) X (I₂) h23 a ha
local notation "χ" => originalGradedCommonDeterminantCharacter n s
local notation "b" => gradedProductCover (s) (e) (contentLocalProductAxes_abs_disjoint (s) a ha)
local notation "l" => ((n + 1 : ℕ) : ℝ)

theorem selected_level_series {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D)
    (hU : U.conjugation.coordinate =
      CoordinateConjugation.complexification (compactLeviCoordinateAlgebra m (s₁)))
    (hB : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (W : T₂) (T : T₁)
    (hA : B.HasAngularLine (l) (T.Y.action.comp
      (blockEquiv μ hμ F hm ho a ha hC hd hw B).symm.toLieHom))
    (hχ : B.HasBlockCharacter (l) (T.Y.action.comp
      (blockEquiv μ hμ F hm ho a ha hC hd hw B).symm.toLieHom)) :
    C.InInducedSeries d W.Y := by
  letI := compactLeviComplexCoordinate_finiteType m (s₁)
  letI := compactLeviComplexCoordinate_finiteType r (s₂)
  obtain ⟨N⟩ := nested μ hμ F hm ho hs a ha
  have hlift := selected_level_lifts μ hμ F hm ho hs a ha δ hX hδ hweight h23 N
  have hsub := selected_block_section μ hμ F hm ho hs a ha δ hX hδ hweight h23 hC hd hw B T hA hχ
  obtain ⟨h₁,h₂,h₃⟩ := block_intersections μ hμ F hm ho a ha hC hd hw B
  have hdet (x : L) : (χ).differential ((J) (x,0)) = (l : ℂ) * (C.lie x).trace := by
    rw [hC,Complex.ofReal_natCast]
    exact split_determinant_trace (s) a ha (C₂).tangent (C₂).tangent_eq x
  exact B.first_of_twisted_tensor (Q₁ := R) (Q₂ := Q)
    (B₂ := compactLeviCoordinateAlgebra n (s))
    (W₀ := (Z₂).inducing)
    (Γ := (Q).leviPairConjugation (C₂).realAdjoint)
    (γ := originalGradedLeviPairConjugation m (s₁))
    (δ := originalGradedLeviPairConjugation r (s₂)) (P₂) N (b) (χ) W
    (gradedCompactRealization m (s₁)) (gradedCompactRealization r (s₂))
    (compactLeviComplexCoordinate_connected n (t)) hB
    (compactLeviComplexCoordinate_connected r (s₂))
    (compactLeviComplexCoordinate_connected m (s₁))
    hU h₁ h₂ h₃ hd (l) hdet (Z₁).inducing hsub hlift

end LevelRefinement
end ClassicalFPP.SectionFour
