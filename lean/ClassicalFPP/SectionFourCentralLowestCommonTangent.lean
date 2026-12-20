import ClassicalFPP.SectionFourCentralLowestFineVector
import ClassicalFPP.SectionFourCentralCompactAveragePair
import ClassicalFPP.SectionFourCentralOrdinaryNestedAmbientPairs
import ClassicalFPP.SectionFourRationalProductTangent

/-! The selected lowest-type Cartan tangent agrees with the full common
compact restriction of the original compact Levi tangent. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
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
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The tangent used in the selected lowest compact Levi type is precisely
the pullback of the tangent of the full common compact stabilizer. -/
theorem centralOriginalLowestCartanTangent_common_inclusion
    (D : AlgebraicGroupLieAlgebra ℂ T) :
    centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform
      ((C).inclusion D) =
    coordinateTangentMap (centralOriginalCommonLeviComplexRestriction s hs μ) D := by
  apply originalCompactLeviAmbient_inclusion_injective n (signedContent μ)
  have hleft := centralOriginalLowestCartanTangent_inclusion
    s hs hpos μ hμ hlen hform ((C).inclusion D)
  have havg := DFunLike.congr_fun
    (centralOriginalCompactAverageLie_inclusion
      s hs hpos μ hμ hlen hform) D
  have hcommon := DFunLike.congr_fun
    (centralOriginalCommonContentLeviAmbientPair_inclusion
      s hs hpos μ hμ hlen hform) D
  change (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform
    ((C).inclusion D) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      (centralOriginalCommonAmbientPair s hs μ).inclusion D at havg
  change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform
        ((C).inclusion D)) =
    (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      (coordinateTangentMap
        (centralOriginalCommonLeviComplexRestriction s hs μ) D)
  calc
    _ = (centralOriginalCompactAverageLie s hs hpos μ hμ hlen hform
      ((C).inclusion D) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := by
        rw [centralOriginalCompactAverageLie_apply]
        exact hleft
    _ = (centralOriginalCommonAmbientPair s hs μ).inclusion D := havg
    _ = (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      (coordinateTangentMap
        (centralOriginalCommonLeviComplexRestriction s hs μ) D) := by
          have hlevi := DFunLike.congr_fun (R).levi_inclusion
            (coordinateTangentMap
              (centralOriginalCommonLeviComplexRestriction s hs μ) D)
          exact hcommon.symm.trans hlevi

/-- Differentiation of any rational compact Levi representation commutes
with restriction to the full common compact stabilizer at its actual
Cartan tangent. -/
theorem centralOriginalLowestCartanTangent_common_action
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V)
    (D : AlgebraicGroupLieAlgebra ℂ T) (v : V) :
    (letI : TauCeti.Comodule ℂ T V := transportedRationalCoaction c
      (centralOriginalCommonLeviComplexRestriction s hs μ);
      RationalComodule.lieAction V D v) =
    (letI : TauCeti.Comodule ℂ B V := c;
      RationalComodule.lieAction V
        (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform
          ((C).inclusion D)) v) := by
  have h := transportedRationalCoaction_tangent c
    (centralOriginalCommonLeviComplexRestriction s hs μ) D v
  rw [← centralOriginalLowestCartanTangent_common_inclusion
    s hs hpos μ hμ hlen hform D] at h
  simpa only [RationalComodule.lieAction_apply] using h

end ClassicalFPP.SectionFour
