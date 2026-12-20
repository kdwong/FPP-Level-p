import ClassicalFPP.SectionFourCentralFineDifferential
import ClassicalFPP.SectionFourOriginalHighestNativeCriterion

/-! The common Cartan action on the actual compact Levi type. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
local notation "C" => originalContentBottomLayerCartan n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The compact projection of the actual common Cartan, lifted into the
tangent Lie algebra of the original compact Levi stabilizer. -/
def centralOriginalLowestCartanTangent :
    (G).cartan →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B := by
  let f : (G).cartan →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B :=
    (C).tangent.comp (G).compactLift
  refine { f with map_lie' := ?_ }
  intro H J
  have hcompact (T : (G).cartan) :
      (((G).compactLift T : (originalNativeCompactWeightData n).h) :
          ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
        (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform T).val := by
    rw [(G).compactLift_include,
      centralOriginalCompactAverageCartanLinear_apply]
    rfl
  have hcomm :
      ⁅((((G).compactLift H : (originalNativeCompactWeightData n).h) :
          ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)),
        (((G).compactLift J : (originalNativeCompactWeightData n).h) :
          ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)⁆ = 0 := by
    rw [hcompact H, hcompact J]
    exact congrArg Subtype.val (trivial_lie_zero (G).cartan (G).cartan
      (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform H)
      (centralOriginalCompactAverageCartanLinear s hs hpos μ hμ hlen hform J))
  apply originalCompactLeviAmbient_inclusion_injective n (signedContent μ)
  change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      (f ⁅H, J⁆) =
    (originalCompactLeviAmbientPair n (signedContent μ)).inclusion ⁅f H, f J⁆
  rw [trivial_lie_zero, map_zero, map_zero,
    (originalCompactLeviAmbientPair n (signedContent μ)).inclusion.map_lie]
  have hH := (C).tangent_eq ((G).compactLift H)
  have hJ := (C).tangent_eq ((G).compactLift J)
  change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
    ((C).tangent ((G).compactLift H)) =
      (((G).compactLift H : (originalNativeCompactWeightData n).h) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) at hH
  change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
    ((C).tangent ((G).compactLift J)) =
      (((G).compactLift J : (originalNativeCompactWeightData n).h) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) at hJ
  change (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
    ⁅(originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      ((C).tangent ((G).compactLift H)),
      (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      ((C).tangent ((G).compactLift J))⁆
  rw [hH, hJ]
  exact hcomm.symm

/-- The tangent lift has exactly the compact average of each common Cartan
element as its image in the original complex symplectic Lie algebra. -/
theorem centralOriginalLowestCartanTangent_inclusion (H : (G).cartan) :
    (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      (centralOriginalLowestCartanTangent s hs hpos μ hμ hlen hform H) =
        (1 / 2 : ℂ) • (H.val + ((G).thetaCartan H).val) := by
  change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion
      ((C).tangent ((G).compactLift H)) = _
  exact ((C).tangent_eq ((G).compactLift H)).trans ((G).compactLift_include H)

end ClassicalFPP.SectionFour
