import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralLowestCartanAction

/-! The selected compact Levi lowest type has the prescribed fine weight vector. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)

/-- In the identical compact Levi lowest type of the selected module,
there is a nonzero vector of the full fine differential. This assertion
does not assert that an irreducible rational common-Cartan constituent
has already been extracted. -/
theorem centralOriginalSelectedLevi_exists_full_fine_vector
    (h42 : (K).Proposition42ForwardStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :
    let Z := (originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
      X δ hX hlow hweight).selectedLevi h23
    letI := Z.lowestType.action
    ∃ v : Fin Z.lowestType.dim → ℂ, v ≠ 0 ∧
      ∀ H : (G).cartan,
        RationalComodule.lieAction (Fin Z.lowestType.dim → ℂ)
          (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) v =
            ((G).lambda - (G).rhoU) H • v := by
  let Z := (originalContentBottomLayerInput n μ hμ
    (central_signedContent_ne_zero s hpos μ hlen hform)
    X δ hX hlow hweight).selectedLevi h23
  letI := Z.lowestType.action
  obtain ⟨v, hv, hcart, _⟩ := Z.lowest.2.1
  refine ⟨v, hv, ?_⟩
  intro H
  have he := hcart ((G).compactLift H)
  change RationalComodule.lieAction (Fin Z.lowestType.dim → ℂ)
    (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) v =
      Z.lowestWeight ((G).compactLift H) • v at he
  rw [he, centralOriginalSelectedLevi_full_fine_differential
    s hs hpos μ hμ hlen hform h42 h23 X δ hX hlow hweight H]

end ClassicalFPP.SectionFour
