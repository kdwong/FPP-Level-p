import ClassicalFPP.SectionFourPlaneCompactTangent
import ClassicalFPP.SectionFourPlaneCompactPlaneEquiv
import ClassicalFPP.SectionFourPlaneOriginalActions
import ClassicalFPP.SectionFourPlaneCompactMultiplicity

/-! The original compact plane inclusion. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

private abbrev intersectionToCompact : planeOriginalCompactIntersection →* planeOriginalCompactSubgroup :=
  Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeOriginalCompactSubgroup
    from inf_le_right)

/-- The actual compact plane in the original special orthogonal group. -/
def planeOriginalPlaneCompactInclusion : O₂ →* planeCompactGroup :=
  planeOriginalCompactEquiv.symm.toMonoidHom.comp
    (intersectionToCompact.comp planeOriginalCompactPlaneEquiv.symm.toMonoidHom)

theorem planeOriginalPlaneCompactInclusion_smooth :
    ContMDiff Iₒ Iₖ ∞ planeOriginalPlaneCompactInclusion := by
  have hi : ContMDiff 𝓘(ℝ, planeOriginalIntersectionModel) Iₖ ∞ intersectionToCompact :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom intersectionToCompact
      (continuous_subtype_val.subtype_mk _)
  exact planeOriginalCompactEquiv_symm_smooth.comp
    (hi.comp planeOriginalCompactPlaneEquiv_symm_smooth)

/-- The matrix of the compact plane inclusion is the original block
diagonal matrix, with determinant character on the active line. -/
theorem planeOriginalPlaneCompactInclusion_submatrix (B : O₂) :
    (planeCompactGeneralLinear (planeOriginalPlaneCompactInclusion B)).val.submatrix
      planeBlockIndices.symm planeBlockIndices.symm =
      Matrix.fromBlocks (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) B.val.val.det) 0 0 B.val.val := by
  have he := congrArg Subtype.val (planeOriginalCompactEquiv.apply_symm_apply
    (intersectionToCompact (planeOriginalCompactPlaneEquiv.symm B)))
  change planeCompactGeneralLinear (planeOriginalPlaneCompactInclusion B) =
    (planeOriginalCompactPlaneEquiv.symm B).val at he
  rw [he, planeOriginalCompactPlaneEquiv_symm]
  change (typeATwoBlockLeviMulEquiv planeBlockIndices _).val.val.submatrix
    planeBlockIndices.symm planeBlockIndices.symm = _
  rw [typeATwoBlockLeviMulEquiv_submatrix]
  rfl

end ClassicalFPP.SectionFour.RealPlane
