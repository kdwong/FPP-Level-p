import ClassicalFPP.SectionFourContentTransformStages
import ClassicalFPP.SectionFourContentStagesRadical
import ClassicalFPP.SectionFourNestedRelativeDegree

/-! The middle-degree identity for the actual original content coarsening. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The compact middle degree for the original fine parabolic is the
sum of the outer and relative middle degrees, with their actual
nilradical representations and compact tangent inclusions. -/
theorem contentTransformNestedData_degree (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0) :
    (originalContentParabolic n μ hμ hc).degree =
      (contentTransformParabolic n μ hμ F hmono hodd hs).degree +
        (contentStagesRelativeData n μ hμ hc F).degree := by
  have hu : (contentTransformParabolic n μ hμ F hmono hodd hs).u ≤
      (originalContentParabolic n μ hμ hc).u :=
    originalGradedRadical_contentTransform_le n (signedContent μ) F hmono hodd
  have hsplit : (originalContentParabolic n μ hμ hc).u.toSubmodule =
      (contentTransformParabolic n μ hμ F hmono hodd hs).u.toSubmodule ⊔
        ((originalContentParabolic n μ hμ hc).u.toSubmodule ⊓
          (contentTransformParabolic n μ hμ F hmono hodd hs).l.toSubmodule) :=
    originalGradedRadical_contentTransform_split n (signedContent μ) F hmono hodd
  exact (contentTransformNestedData n μ hμ hc F hmono hodd hs).degree_add
    (compactCoordinateAlgebraicPointsSeparate n) hu hsplit

end ClassicalFPP.SectionFour
