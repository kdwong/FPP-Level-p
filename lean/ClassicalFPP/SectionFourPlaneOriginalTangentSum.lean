import ClassicalFPP.SectionFourPlaneOriginalCompactGroup

/-! The original parabolic and special orthogonal tangent spaces span the
original general linear tangent space. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

/-- The sum of the differentials of the two original inclusions is surjective. -/
theorem planeOriginalParabolicCompact_tangent_sum :
    Function.Surjective
      ((LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
          planeRealParabolicGroup.subtype).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
          planeOriginalCompactSubgroup.subtype).toLinearMap) := by
  let E := LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin 3) (Fin 3) ℝ)
  obtain ⟨EP, hEP⟩ := exists_typeAParabolicLieAlgebraEquiv planeRealWeights
  obtain ⟨ES, hES⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := Fin 3)
  intro X
  let Y := E X
  let S : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    ⟨!![0, 0, Y 0 2; 0, 0, Y 1 2; -Y 0 2, -Y 1 2, 0],
      (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  let P : planeRealParabolicAlgebra := ⟨Y - S.val,
    (mem_planeRealParabolicAlgebra _).mpr (by simp [S])⟩
  let Z := ES.symm S
  let e := planeOriginalCompactEquiv.toMonoidHom
  let ZK := LieGroups.homLieDifferential (I := Iₖ) (J := Iₖ) e Z
  refine ⟨(EP.symm P, ZK), ?_⟩
  apply E.injective
  change E (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ)
      planeRealParabolicGroup.subtype (EP.symm P) +
    LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
      planeOriginalCompactSubgroup.subtype ZK) = Y
  rw [map_add, ← hEP, EP.apply_symm_apply]
  have hc := LieGroups.homLieDifferential_comp e planeOriginalCompactSubgroup.subtype
    planeOriginalCompactEquiv_smooth planeOriginalCompactSubtype_smooth
  rw [planeOriginalCompactEquiv_inclusion] at hc
  have hk : E (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
      planeOriginalCompactSubgroup.subtype ZK) = S.val := by
    change E ((LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ)
      planeOriginalCompactSubgroup.subtype).comp
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₖ) e) Z) = _
    rw [← hc]
    have hd := planeCompactGeneralLinear_differential Z
    have hz : (2 : ℝ) • (show planeCompactRealModel from Z).val = S.val :=
      (hES Z).symm.trans (congrArg Subtype.val (ES.apply_symm_apply S))
    ext i j
    have hij := congrArg (fun M : Mat ↦ (M i j).re) hd
    simpa only [planeMatrixVelocity, planeComplexificationCLM, realMatrixLieInclusion_apply,
      Complex.ofReal_re] using hij.trans (congrArg (fun M ↦ M i j) hz)
  rw [hk]
  exact sub_add_cancel Y S.val

end ClassicalFPP.SectionFour.RealPlane
