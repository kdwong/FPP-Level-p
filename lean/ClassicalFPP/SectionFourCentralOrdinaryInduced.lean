import ClassicalFPP.SectionFourCentralOrdinarySplitDataActual

/-! The genuine normalized real induction of the central Levi coefficient. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "N" => centralOriginalOrdinaryNormalizedData_actual s hs hpos μ hμ hlen hform
local notation "D" => centralOriginalOrdinarySplitData_actual s hs hpos μ hμ hlen hform
local notation "L" => centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- Normalized induction from the actual central real parabolic, with its
canonical half-density, full compact stabilizer, and the prescribed
continuous split differential. -/
def centralOriginalOrdinaryInduced
    (Z : Representations L) (ν : Module.Dual ℂ (G).splitSpace) :
    Representations (originalSymplecticCartanPair n).pairCoordinates :=
  ((N).parameterFunctor ((D).character ν)
    (originalSymplecticCartanPair n).preservesBracket).obj Z

/-- The continuous inducing character has exactly the prescribed
differential on the actual ordinary parabolic. -/
theorem centralOriginalOrdinaryInducingCharacter_differential
    (ν : Module.Dual ℂ (G).splitSpace)
    (X : (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform)) :
    ((D).character ν).differential X =
      ν (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform X) :=
  (D).differential ν X

/-- The continuous inducing character is trivial on every component of
the full compact stabilizer. -/
theorem centralOriginalOrdinaryInducingCharacter_compact
    (ν : Module.Dual ℂ (G).splitSpace) :
    (((D).character ν).value :
      ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) = 1 :=
  (D).compact_trivial ν

end ClassicalFPP.SectionFour
