import ClassicalFPP.SectionFourPlaneOriginalCompactInduction
import ClassicalFPP.TypeABlockDeterminant

/-! The compact inducing group contains the graph B ↦ (det B,B) of the
determinant character of the original orthogonal plane group. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O₂" => planeOriginalPlaneCompact
local notation "L" => typeAParabolicLeviSubgroup planeRealWeights
local notation "C" => planeOriginalCompactIntersection

private def determinantLine : O₂ →* GL (Fin 1) ℝ :=
  (Units.map (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)).toMonoidHom).comp
    (GeneralLinearGroup.det.comp (O₂).subtype)

private theorem determinant_square (B : O₂) : B.val.val.det * B.val.val.det = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
    ((mem_typeAGeneralLinearOrthogonalSubgroup B.val).mp B.property))
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h

private theorem determinantLine_orthogonal (B : O₂) :
    determinantLine B ∈ typeAGeneralLinearOrthogonalSubgroup (Fin 1) := by
  rw [mem_typeAGeneralLinearOrthogonalSubgroup, Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.mul_apply, determinantLine, Algebra.algebraMap_eq_smul_one] using determinant_square B

private def compactPlaneLevi : O₂ →* L :=
  (typeATwoBlockLeviMulEquiv planeBlockIndices).toMonoidHom.comp
    (determinantLine.prod (O₂).subtype)

private theorem compactPlaneLevi_orthogonal (B : O₂) :
    (compactPlaneLevi B).val ∈ typeAGeneralLinearOrthogonalSubgroup (Fin 3) :=
  (typeATwoBlockLeviMulEquiv_mem_orthogonal_iff planeBlockIndices _).mpr
    ⟨determinantLine_orthogonal B, B.property⟩

private theorem compactPlaneLevi_determinant (B : O₂) :
    (compactPlaneLevi B).val.val.det = 1 := by
  change (typeATwoBlockLeviMulEquiv planeBlockIndices (determinantLine B, B.val)).val.val.det = 1
  rw [det_typeABlockLevi]
  simpa [Matrix.det_fin_one, determinantLine, Algebra.algebraMap_eq_smul_one] using determinant_square B

/-- The original block diagonal inclusion of the orthogonal plane in
the determinant-one compact inducing subgroup. Its active line is det B. -/
def planeOriginalCompactPlaneSection : O₂ →* C where
  toFun B := ⟨(compactPlaneLevi B).val, ⟨(compactPlaneLevi B).property.1,
    (mem_planeOriginalCompactSubgroup _).mpr
      (Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_typeAGeneralLinearOrthogonalSubgroup _).mp (compactPlaneLevi_orthogonal B),
          compactPlaneLevi_determinant B⟩)⟩⟩
  map_one' := Subtype.ext (congrArg (fun l : L ↦ l.val) (map_one compactPlaneLevi))
  map_mul' B D := Subtype.ext (congrArg (fun l : L ↦ l.val) (map_mul compactPlaneLevi B D))

/-- Projection to the original plane Levi factor is a left inverse of
the original compact block diagonal inclusion. -/
theorem planeOriginalCompactPlaneProjection_section (B : O₂) :
    planeOriginalCompactPlaneProjection (planeOriginalCompactPlaneSection B) = B := by
  apply Subtype.ext
  let jL : L →* planeRealParabolicGroup := Subgroup.inclusion
    (show L ≤ planeRealParabolicGroup from inf_le_left)
  have hr : typeAParabolicLeviRetraction planeRealWeights (jL (compactPlaneLevi B)) =
      compactPlaneLevi B :=
    DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion planeRealWeights)
      (compactPlaneLevi B)
  change ((typeATwoBlockLeviMulEquiv planeBlockIndices).symm
    (typeAParabolicLeviRetraction planeRealWeights
      (jL (compactPlaneLevi B)))).2 = B.val
  rw [hr]
  change ((typeATwoBlockLeviMulEquiv planeBlockIndices).symm
    (typeATwoBlockLeviMulEquiv planeBlockIndices (determinantLine B, B.val))).2 = B.val
  rw [MulEquiv.symm_apply_apply]

theorem planeOriginalCompactPlaneProjection_surjective :
    Function.Surjective planeOriginalCompactPlaneProjection :=
  fun B ↦ ⟨planeOriginalCompactPlaneSection B, planeOriginalCompactPlaneProjection_section B⟩

end ClassicalFPP.SectionFour.RealPlane
