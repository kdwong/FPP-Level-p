import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourPlateauContentChain
import ClassicalFPP.SectionFourProposition43Theorem

/-! The spectral bound of Proposition 4.3 on the retained nonzero blocks. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hc : signedContent μ ≠ 0)
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hw : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "f" => contentChainGrading (signedContent μ)
local notation "d" => f ∘ signedContent μ

include hp in
/-- Every actual nonzero chain factor meeting a retained plateau axis
satisfies the low spectral bound. -/
theorem plateau_retained_spectrum_bound {ℓ h : ℝ}
    (h43 : Proposition43NonzeroConclusion n μ hμ X δ hX hlow hw h23 hc ℓ h)
    (a : ℝ) (ha : 0 < a)
    (S : ContentTransformSelectedLeviFactors n μ hμ
      (contentChainGrading (signedContent μ)) (contentChainGrading_monotone (signedContent μ))
      (contentChainGrading_odd (signedContent μ)) (contentChainTransform_ne_zero (signedContent μ) hc)
      (contentChainBottomLayerCartan n μ hμ hc) X (contentChainBottomLayerInput n μ hμ hc X δ hX hlow hw)
      h23 a ha)
    (R : ContentLevelUnitaryRealization d a ha μ S.Y) (i : Fin n)
    (hi : (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hgrade : |d i| = a) :
    ∀ x ∈ R.datum.spectrum, |x - contentLevelDelta d a| ≤ ℓ := by
  obtain ⟨j, hj, hsmall⟩ := plateau_retained_content_chain_anchor μ hμ hp i hi
  exact h43.1 a ha S R ⟨j, hj.trans hgrade, hsmall⟩

end ClassicalFPP.SectionFour
