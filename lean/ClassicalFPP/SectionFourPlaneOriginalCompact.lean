import ClassicalFPP.SectionFourPlaneOriginalEvaluation
import ClassicalFPP.SectionFourPlaneCompactLie

/-! The actual special orthogonal inclusion in the defining general linear group. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)

/-- The defining inclusion of the original special orthogonal compact group. -/
def planeCompactGeneralLinear : planeCompactGroup →* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ).subtype.toHomUnits

theorem planeCompactGeneralLinear_smooth : ContMDiff Iₖ Iₘ ∞ planeCompactGeneralLinear := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact contMDiff_specialOrthogonalCayley_coe (J := Fin 3)

/-- The actual tangent inclusion is the defining matrix velocity used
in the compact source differential. -/
theorem planeCompactGeneralLinear_differential
    (X : GroupLieAlgebra Iₖ planeCompactGroup) :
    realMatrixLieInclusion (LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X)) =
        planeMatrixVelocity X := by
  have he : matrixGroupLieDifferential planeCompactGeneralLinear planeCompactGeneralLinear_smooth X =
      (2 : ℝ) • (show planeCompactRealModel from X).val := by
    rw [matrixGroupLieDifferential_apply]
    change (mfderiv Iₖ Iₘ (fun g : planeCompactGroup ↦ g.val) 1) X = _
    rw [mfderiv_specialOrthogonalCayley_coe_one]
    rfl
  change realMatrixLieInclusion
    (matrixGroupLieDifferential planeCompactGeneralLinear planeCompactGeneralLinear_smooth X) = _
  rw [he]
  rfl

/-- The compact inclusion agrees with the actual group inclusion under
the two complexified defining matrix identifications. -/
theorem planeCompactGeneralLinear_complexified :
    (generalLinearMatrixLieEquiv (I := Fin 3)).toLieHom.comp
        (complexificationLieHom
          (LieGroups.homLieHom planeCompactGeneralLinear planeCompactGeneralLinear_smooth)) =
      compactLie.incl.comp planeCompactLieEquiv.toLieHom := by
  apply LieHom.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
  | tmul z X =>
    change generalLinearMatrixLieEquiv (z ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X) =
        (planeCompactLieEquiv (z ⊗ₜ[ℝ] X)).val
    rw [generalLinearMatrixLieEquiv_tmul, planeCompactLieEquiv_tmul,
      planeCompactGeneralLinear_differential]

end ClassicalFPP.SectionFour.RealPlane
