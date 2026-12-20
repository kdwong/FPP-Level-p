import ClassicalFPP.SectionFourCentralCommonRootCoordinates
import ClassicalFPP.SectionFourCentralOriginalCartanGeometry

/-! The native and mixed Cartan inclusions into the same fine Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The native-to-mixed Cartan equivalence restricts to the original
fine Levi for the central normal form. -/
def centralOriginalFineLeviCartanChange : (Q).l ≃ₗ⁅ℂ⁆ (Q).l :=
  (centralNativeFullCartanAmbientEquiv s hs).ofSubalgebras (Q).l (Q).l
    (centralNativeFullCartanAmbientEquiv_map_rotationLevi s hs (signedContent μ)
      (central_normal_content_paired_neg s hs μ hlen hform))

/-- The two Cartan inclusions into the fine Levi are intertwined by its
restricted automorphism. -/
theorem centralOriginalFineLeviCartanChange_cartan :
    (centralOriginalFineLeviCartanChange hs hpos μ hμ hlen hform).toLieHom.comp
      (LieSubalgebra.inclusion (Q).cartan_le_levi) =
    (LieSubalgebra.inclusion (G).cartan_le_levi).comp
      (centralNativeFullCartanEquiv s hs).toLieHom := by
  apply LieHom.ext
  intro H
  rfl

end ClassicalFPP.SectionFour
