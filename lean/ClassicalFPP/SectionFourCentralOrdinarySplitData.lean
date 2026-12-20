import ClassicalFPP.SectionFourCentralOrdinarySplitCharacterLie
import ClassicalFPP.OrdinarySplitCharacterFromInvariantProjection

/-! Rational split characters for the central ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The sole rational-invariance identity required to integrate all split
differentials with trivial full compact character. -/
def CentralSplitProjectionInvariant : Prop :=
  ∀ X : S,
    (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform).rTensor B
        ((Q).adjoint.coact X) =
      centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform X ⊗ₜ[ℂ]
        (1 : B)

/-- The actual normalized ordinary parabolic has all split characters once
the rational compact stabilizer fixes the split projection. -/
def centralOriginalOrdinarySplitData
    (hfixed : CentralSplitProjectionInvariant s hs hpos μ hμ hlen hform) :
    OrdinaryInduction.SplitData
      (centralOriginalOrdinaryNormalizedData_actual s hs hpos μ hμ hlen hform)
      (G).splitSpace :=
  OrdinaryInduction.splitDataOfInvariantProjection
    (centralOriginalOrdinaryNormalizedData_actual s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinarySplitProjection_surjective s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinarySplitProjection_bracket_zero s hs hpos μ hμ hlen hform)
    hfixed
    (centralOriginalOrdinarySplitProjection_compact_zero s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
