import ClassicalFPP.SectionFourPlaneOriginalCircle

/-! Compatibility of the original circle inclusion with the two Cartan normalizations. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

private abbrev intersectionToParabolic : planeOriginalCompactIntersection →* planeRealParabolicGroup :=
  Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeRealParabolicGroup
    from inf_le_left)

private def planeToParabolic : O₂ →* planeRealParabolicGroup :=
  intersectionToParabolic.comp planeOriginalCompactPlaneEquiv.symm.toMonoidHom

private theorem planeToParabolic_smooth : ContMDiff Iₒ Iₚ ∞ planeToParabolic :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom planeToParabolic
    ((continuous_subtype_val.subtype_mk _).comp planeOriginalCompactPlaneHomeomorph.symm.continuous)

private theorem planeToParabolic_compact :
    planeCompactGeneralLinear.comp planeOriginalPlaneCompactInclusion =
      planeRealParabolicGroup.subtype.comp planeToParabolic := by
  apply MonoidHom.ext
  intro B
  exact congrArg Subtype.val (planeOriginalCompactEquiv.apply_symm_apply
    ((Subgroup.inclusion (show planeOriginalCompactIntersection ≤ planeOriginalCompactSubgroup
      from inf_le_right)) (planeOriginalCompactPlaneEquiv.symm B)))

private theorem planeToParabolic_levi :
    planeOriginalLeviProjection.comp planeToParabolic = (O₂).subtype := by
  apply MonoidHom.ext
  intro B
  exact congrArg Subtype.val (planeOriginalCompactPlaneEquiv.apply_symm_apply B)

/-- The defining velocity of the actual compact plane inclusion at the
original circle generator is exactly the original rotation L₀₁. -/
theorem planeOriginalCircleTangent_ambient_matrix :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear
        (LieGroups.homLieDifferential (I := Iₒ) (J := Iₖ)
          planeOriginalPlaneCompactInclusion planeOriginalCircleTangent)) =
      !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  let Z := planeOriginalCircleTangent
  let A := LieGroups.homLieDifferential (I := Iₒ) (J := Iₚ) planeToParabolic Z
  let X := LieGroups.homLieDifferential (I := Iₒ) (J := Iₖ) planeOriginalPlaneCompactInclusion Z
  let M := LieGroups.unitsLieAlgebraEquiv
    (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) planeCompactGeneralLinear X)
  have hcomp := LieGroups.homLieDifferential_comp planeOriginalPlaneCompactInclusion
    planeCompactGeneralLinear planeOriginalPlaneCompactInclusion_smooth planeCompactGeneralLinear_smooth
  have hpcomp := LieGroups.homLieDifferential_comp planeToParabolic planeRealParabolicGroup.subtype
    planeToParabolic_smooth
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1
  rw [planeToParabolic_compact] at hcomp
  have hM : M = LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) planeRealParabolicGroup.subtype A) :=
    congrArg LieGroups.unitsLieAlgebraEquiv
      (DFunLike.congr_fun (hcomp.symm.trans hpcomp) Z)
  obtain ⟨EP, hEP⟩ := exists_typeAParabolicLieAlgebraEquiv planeRealWeights
  have hpM : M ∈ planeRealParabolicAlgebra := by
    rw [hM, ← hEP A]
    exact (EP A).property
  have hLcomp := LieGroups.homLieDifferential_comp planeToParabolic planeOriginalLeviProjection
    planeToParabolic_smooth planeOriginalLeviProjection_smooth
  rw [planeToParabolic_levi] at hLcomp
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = !![0, 1; -1, 0] := by
    rw [hM, ← planeOriginalLeviProjection_differential A]
    have hd := DFunLike.congr_fun hLcomp Z
    change LieGroups.homLieDifferential (I := Iₒ) (J := I₂) (O₂).subtype Z =
      LieGroups.homLieDifferential (I := Iₚ) (J := I₂) planeOriginalLeviProjection A at hd
    rw [← hd]
    exact planeOriginalCircleTangent_matrix
  have hcast : realMatrixLieInclusion M = planeMatrixVelocity X :=
    planeCompactGeneralLinear_differential X
  have hskew : M.transpose = -M := by
    ext i j
    apply Complex.ofReal_injective
    have hh := congrArg (fun Q : Mat ↦ Q i j) (planeMatrixVelocity_transpose X)
    rw [← hcast] at hh
    simpa only [Matrix.transpose_apply, Matrix.neg_apply,
      realMatrixLieInclusion_apply, Complex.ofReal_neg] using hh
  obtain ⟨h02, h12⟩ := (mem_planeRealParabolicAlgebra M).mp hpM
  have h20 : M 2 0 = 0 := by
    have hh := congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q 0 2) hskew
    change M 2 0 = -M 0 2 at hh
    simpa only [h02, neg_zero] using hh
  have h21 : M 2 1 = 0 := by
    have hh := congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q 1 2) hskew
    change M 2 1 = -M 1 2 at hh
    simpa only [h12, neg_zero] using hh
  have h22 : M 2 2 = 0 := by
    have hh := congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q 2 2) hskew
    change M 2 2 = -M 2 2 at hh
    linarith
  have h00 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 0 0) hsub
  have h01 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 0 1) hsub
  have h10 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 1 0) hsub
  have h11 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ Q 1 1) hsub
  change M 0 0 = 0 at h00
  change M 0 1 = 1 at h01
  change M 1 0 = -1 at h10
  change M 1 1 = 0 at h11
  change M = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, h02, h12, h20, h21, h22]

theorem planeOriginalCircleTangent_compactLie :
    planeCompactLieEquiv (1 ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := Iₒ) (J := Iₖ)
        planeOriginalPlaneCompactInclusion planeOriginalCircleTangent) = compactRotation 0 1 := by
  apply Subtype.ext
  rw [planeCompactLieEquiv_tmul, one_smul, ← planeCompactGeneralLinear_differential,
    planeOriginalCircleTangent_ambient_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [realMatrixLieInclusion_apply, compactRotation, rotation, Matrix.single]

end ClassicalFPP.SectionFour.RealPlane
