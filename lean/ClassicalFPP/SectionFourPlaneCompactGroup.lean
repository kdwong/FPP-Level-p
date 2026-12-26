import ClassicalFPP.RetainedTypeADeterminantKernelAtlas

/-! The actual orthogonal plane and its reflection, independent of an inducing module. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Matrix ContDiff Manifold Matrix.Norms.Operator SpecialOrthogonalCayley

namespace ClassicalFPP.SectionFour.RealPlane

set_option quotPrecheck false
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev planeOriginalPlaneCompact := typeAGeneralLinearOrthogonalSubgroup (Fin 2)
abbrev planeOriginalPlaneCompactModel :=
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ))

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

instance planeOriginalPlaneCompactChart :
    ChartedSpace planeOriginalPlaneCompactModel planeOriginalPlaneCompact :=
  typeAOrthogonalChartedSpace 0

instance planeOriginalPlaneCompactLie : LieGroup Iₒ ∞ planeOriginalPlaneCompact :=
  lieGroup_typeAOrthogonal 0

instance planeOriginalPlaneCompactLieRegularity :
    LieGroup Iₒ (minSmoothness ℝ 3) planeOriginalPlaneCompact :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

instance planeOriginalPlaneCompactSpace : CompactSpace planeOriginalPlaneCompact :=
  compactSpace_typeAGeneralLinearOrthogonalSubgroup 0

local notation "O₂" => planeOriginalPlaneCompact

/-- The original orthogonal reflection in the second coordinate. -/
abbrev planeOriginalPlaneReflection : O₂ := typeAOrthogonalReflection (1 : Fin 2)

theorem planeOriginalPlaneReflection_val :
    planeOriginalPlaneReflection.val.val = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end ClassicalFPP.SectionFour.RealPlane
