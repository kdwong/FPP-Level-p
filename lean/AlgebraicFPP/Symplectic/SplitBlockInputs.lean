import AlgebraicFPP.Symplectic.SplitRefinedInputs
import AlgebraicFPP.Symplectic.UnitaryTensorRestrict
import AlgebraicFPP.Symplectic.SplitLevelFactors

/-! The inducing conditions for the first factor of the actual intermediate module selected in Theorem 2.3. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3250000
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
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht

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
local notation "m" => p + q
local notation "e" => contentLocalProductAxes s a ha
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "r" => (contentLocalComplementSet s a).card
local notation "s₁" => s ∘ (e).symm ∘ Sum.inl
local notation "s₂" => s ∘ (e).symm ∘ Sum.inr
local notation "S" => originalRotationLeviLie r (s₂)
local notation "M" => contentLocalNativeFactorLieEquiv s a ha
local notation "t₁" => t ∘ (e).symm ∘ Sum.inl
local notation "t₂" => t ∘ (e).symm ∘ Sum.inr
local notation "P" => originalGradedLeviPair m (s₁)
local notation "P₂" => originalGradedLeviPair r (s₂)
local notation "P₁" => originalGradedLeviPair m (t₁)
local notation "J₁" => contentLeviProductLieJoin t (e)
local notation "habs" => refined_separate c F ho a ha
local notation "hsep" => fun i k he ↦ (habs) i k (congrArg abs he)
local notation "T₁" => LeviTensorFactors (t) (e) (hsep)
    ((R).leviPairConjugation (C₁).realAdjoint) (Z₁).inducing
local notation "l" => ((n + 1 : ℕ) : ℝ)
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "Ξ" => originalNativeFullWeightBasis n
local notation "σ" => signedLevelIndex (s) a ha
open RealFineSupport

theorem level_block_inputs {U : UnitarySignatureContext (P) p q} {C : UnitaryMatrixCoordinates U}
    (hC : C.lie = (M)) {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (hw : (η) = d.lowestWeight)
    {A D : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing D] [HopfAlgebra ℂ D]
    (B : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] A) D)
    (T : T₁) (Φ : (Λ)) (hr : ∀ i, ((Ξ).repr Φ i).im = 0)
    (hlabel : d.LabelledCharacter
      (fun j ↦ (signedPair (c) (fun i ↦ ((Ξ).repr Φ i).re) ((σ) j)).2 + (t₀)))
    (hχ : (R).HasLeviInfinitesimalCharacter (Z₁).inducing
      (@Sub.sub (Λ) inferInstance Φ (R).rhoU)) :
    B.HasAngularLine (l) (T.Y.action.comp
      (blockEquiv μ hμ F hm ho a ha hC hd hw B).symm.toLieHom) ∧
    B.HasBlockCharacter (l) (T.Y.action.comp
      (blockEquiv μ hμ F hm ho a ha hC hd hw B).symm.toLieHom) := by
  have h := refined_inputs μ hμ F hm ho hs a ha hC hd hw B
    (Z₁).inducing (Z₁).lowestType (Z₁).lowestWeight (Z₁).lowest
    (Z₁).weight_shift.symm Φ hr hlabel hχ
  exact B.tensor_inducing_conditions (Q₁ := R) (A₁ := compactLeviCoordinateAlgebra m (t₁))
    (A₂ := compactLeviCoordinateAlgebra r (t₂))
    («P₁» := P₁) («P₂» := originalGradedLeviPair r (t₂))
    (j := J₁) (U := (Z₁).inducing) T (blockEquiv μ hμ F hm ho a ha hC hd hw B)
    ((refinedBlockProduct μ hμ F hm ho a ha hC hd hw B).toLieHom.comp (LieHom.inl ℂ B.levi (S))) (refinedBlockProduct_first μ hμ F hm ho a ha hC hd hw B) (l) h.1 h.2

end LevelRefinement
end ClassicalFPP.SectionFour
