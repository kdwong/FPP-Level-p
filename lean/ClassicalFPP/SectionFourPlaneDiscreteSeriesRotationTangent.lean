import ClassicalFPP.SectionFourPlaneCompactTangent
import ClassicalFPP.SectionFourPlaneDiscreteSeriesFullCovariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential

/-! The smooth rotation curve and its tangent in the original orthogonal plane. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "𝔤₂" => GroupLieAlgebra I₂ (Matrix.GeneralLinearGroup (Fin 2) ℝ)

private theorem planeDiscreteCircleRotation_real_matrix (t : ℝ) :
    (planeDiscreteCircleRotation t).val.val = (sl2Rotation t).val := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i j).re)
    (planeDiscreteCircleRotation_matrix t)
  simpa [planeDiscreteCompactMatrix_apply] using h

/-- The standard rotation curve is smooth in the actual orthogonal-plane
Lie group structure. -/
theorem planeDiscreteCircleRotation_smooth :
    ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ planeDiscreteCircleRotation := by
  apply (contMDiff_into_typeAOrthogonalCayley_iff (0 : Fin 2)
    planeDiscreteCircleRotation).mpr
  have he (i j : Fin 2) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (sl2Rotation t).val i j) :=
    (contMDiff_sl2Entry i j).comp contMDiff_sl2Rotation
  have hentry (i j : Fin 2) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (planeDiscreteCircleRotation t).val.val i j) := by
    simpa only [planeDiscreteCircleRotation_real_matrix] using he i j
  have hs (i j : Fin 2) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
        (fun t : ℝ => Matrix.single i j
          ((planeDiscreteCircleRotation t).val.val i j)) := by
    let L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
    exact L.contDiff.contMDiff.comp (hentry i j)
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ =>
    contMDiff_finsetSum (t := Finset.univ) fun j _ => hs i j).congr ?_
  exact fun t => Matrix.matrix_eq_sum_single (planeDiscreteCircleRotation t).val.val

theorem planeDiscreteCircleRotation_zero :
    planeDiscreteCircleRotation 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [planeDiscreteCircleRotation_real_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sl2Rotation]

/-- The defining matrix has the standard skew-symmetric velocity at zero. -/
theorem planeDiscreteCircleRotation_matrix_derivative :
    HasDerivAt (fun t : ℝ => (planeDiscreteCircleRotation t).val.val)
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  have he : (fun t : ℝ => (planeDiscreteCircleRotation t).val.val) =
      (fun t : ℝ => (sl2Rotation t).val) :=
    funext planeDiscreteCircleRotation_real_matrix
  rw [he]
  convert sl2Rotation_hasDerivAt_zero using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sl2CompactGenerator, sl2E, sl2F, Matrix.single]

/-- The matrix velocity of the actual rotation tangent equals the
standard circle generator. -/
theorem planeDiscreteCircleRotation_tangent_matrix :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₒ) (J := I₂)
        planeOriginalPlaneCompact.subtype
        (rootCompactGenerator (I := Iₒ) planeDiscreteCircleRotation
          planeDiscreteCircleRotation_zero)) =
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  let γ := planeDiscreteCircleRotation
  let i := planeOriginalPlaneCompact.subtype
  have hi : ContMDiff Iₒ I₂ ∞ i := contMDiff_typeAOrthogonal_subtype 0
  have hc : ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ (i ∘ γ) :=
    hi.comp planeDiscreteCircleRotation_smooth
  have h0 : (i ∘ γ) 0 = 1 := by simp [γ, planeDiscreteCircleRotation_zero]
  have hroot := rootCompactGenerator_comp_monoidHom i hi γ
    planeDiscreteCircleRotation_smooth planeDiscreteCircleRotation_zero
  rw [← hroot, LieGroups.unitsLieAlgebraEquiv_apply]
  change (LieGroups.lieAlgebraModelEquiv (I := I₂)
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
        GroupLieAlgebra I₂ (Matrix (Fin 2) (Fin 2) ℝ)ˣ →L[ℝ]
          Matrix (Fin 2) (Fin 2) ℝ)
      (rootCompactGenerator (I := I₂) (i ∘ γ) h0) =
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  rw [LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
  have hval : ContMDiff I₂ 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
      (Units.val : (Matrix (Fin 2) (Fin 2) ℝ)ˣ → Matrix (Fin 2) (Fin 2) ℝ) :=
    Units.contMDiff_val
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂)
    (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (f := i ∘ γ) (g := Units.val) 0
    (hval.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) 1
  rw [h0] at hchain
  rw [rootCompactGenerator_eq_mfderiv]
  change (mfderiv I₂ 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) Units.val 1)
    ((mfderiv 𝓘(ℝ, ℝ) I₂ (i ∘ γ) 0) 1) = _
  have hmatrix :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Units.val ∘ i ∘ γ) 0) 1 =
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    erw [mfderiv_eq_fderiv,
      planeDiscreteCircleRotation_matrix_derivative.hasFDerivAt.fderiv]
    change (1 : ℝ) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = _
    simp
  exact hchain.symm.trans hmatrix

/-- The tangent of the standard rotation curve is the previously fixed
circle generator of the original orthogonal plane. -/
theorem planeDiscreteCircleRotation_tangent :
    rootCompactGenerator (I := Iₒ) planeDiscreteCircleRotation
      planeDiscreteCircleRotation_zero = planeOriginalCircleTangent := by
  obtain ⟨D, hD⟩ := exists_typeAOrthogonal_matrixLieEquiv (0 : Fin 2)
  apply D.injective
  apply Subtype.ext
  calc
    (D (rootCompactGenerator (I := Iₒ) planeDiscreteCircleRotation
      planeDiscreteCircleRotation_zero)).val =
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [hD]
          exact planeDiscreteCircleRotation_tangent_matrix
    _ = (D planeOriginalCircleTangent).val := by
      rw [hD]
      exact planeOriginalCircleTangent_matrix.symm

/-- The actual circle tangent acts by \(i\) times the Cartan operator on
the constructed plane module. -/
theorem planeDiscreteActualLieAction_circleTangent (k : ℕ) :
    planeDiscreteActualLieAction k
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₒ) (J := I₂)
        planeOriginalPlaneCompact.subtype planeOriginalCircleTangent) =
      Complex.I • planeDiscreteH k := by
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    realMatrixLieInclusion (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  have hp : planeTracelessProjection R = Complex.I • planeH := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planeTracelessProjection, planeH, R,
        realMatrixLieInclusion_apply, Complex.I_sq]
  change planeDiscreteLieAction k
    (planeTracelessProjection
      (generalLinearMatrixLieEquiv
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₒ) (J := I₂)
          planeOriginalPlaneCompact.subtype planeOriginalCircleTangent))) = _
  rw [generalLinearMatrixLieEquiv_tmul, one_smul,
    planeOriginalCircleTangent_matrix]
  change planeDiscreteLieAction k (planeTracelessProjection R) = _
  rw [hp, map_smul, planeDiscreteLieAction_H]

end ClassicalFPP.SectionFour.RealPlane
