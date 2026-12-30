import AlgebraicFPP.Symplectic.SplitLevelSpectator
import AlgebraicFPP.Symplectic.SplitLevelNesting
import AlgebraicFPP.Symplectic.SplitLeviCovers
import ClassicalFPP.SectionFourContentTransformFactors

/-! Hermitian factors of the selected intermediate module before the
determinant shift, with the complementary symplectic planes unchanged. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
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
local notation "e" => contentLocalProductAxes s a ha
local notation "habs" => refined_separate c F ho a ha
local notation "hsep" => fun i k he ↦ (habs) i k (congrArg abs he)
local notation "T₁" => LeviTensorFactors (t) (e) (hsep)
    ((R).leviPairConjugation (C₁).realAdjoint) (Z₁).inducing

theorem selected_level_factors
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X)
    (hH : H.Nondegenerate) : Nonempty (T₁) := by
  obtain ⟨H₁,h₁⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity (I₁) h23).mp ⟨H,hH⟩
  exact originalAdaptedLevi_factors_exist μ hμ (t) (ht)
    (originalContentTransform_adapted n μ hμ (G) (gm) (go)) (e) (hsep) (habs)
    (C₁).realAdjoint (Z₁).inducing (Z₁).irreducible
    ((Z₁).inducing.admissible (Z₁).harishChandra) H₁ h₁

end LevelRefinement
end ClassicalFPP.SectionFour
