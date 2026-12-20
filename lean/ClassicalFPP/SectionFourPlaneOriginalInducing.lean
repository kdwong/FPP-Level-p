import ClassicalFPP.SectionFourPlaneOriginalNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction

/-! Inflation from the actual plane Levi factor and normalized induction. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.NormalizedParabolic
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ planeRealParabolicGroup

/-- Projection of the actual line--plane parabolic onto its plane Levi factor. -/
def planeOriginalLeviProjection : planeRealParabolicGroup →* GL (Fin 2) ℝ :=
  (MonoidHom.snd (GL (Fin 1) ℝ) (GL (Fin 2) ℝ)).comp (leviBlocks planeBlockIndices)

theorem planeOriginalLeviProjection_smooth :
    ContMDiff Iₚ I₂ ∞ planeOriginalLeviProjection :=
  (contMDiff_leviBlocks planeBlockIndices).snd

theorem planeOriginalLeviProjection_val (g : planeRealParabolicGroup) :
    (planeOriginalLeviProjection g).val = g.val.val.submatrix Fin.castSucc Fin.castSucc := by
  have h := typeATwoBlockLeviMulEquiv_submatrix planeBlockIndices (leviBlocks planeBlockIndices g)
  have hr : typeATwoBlockLeviMulEquiv planeBlockIndices (leviBlocks planeBlockIndices g) =
      typeAParabolicLeviRetraction planeRealWeights g := MulEquiv.apply_symm_apply _ _
  rw [hr] at h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ ↦
    M (.inr i) (.inr j)) h
  change (typeAParabolicLeviRetraction planeRealWeights g).val.val
    (planeBlockIndices.symm (.inr i)) (planeBlockIndices.symm (.inr j)) =
      (planeOriginalLeviProjection g).val i j at hij
  rw [typeAParabolicLeviRetraction_apply] at hij
  fin_cases i <;> fin_cases j <;>
    simpa [planeRealWeights, typeATwoBlockWeights, planeBlockIndices, Matrix.submatrix] using hij.symm

/-- The differential of the actual Levi projection is the upper-left
two-by-two submatrix of the differential of the defining representation. -/
theorem planeOriginalLeviProjection_differential (X : 𝔭) :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₚ) (J := I₂) planeOriginalLeviProjection X) =
    (LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (planeRealParabolicGroup).subtype X)).submatrix
        Fin.castSucc Fin.castSucc := by
  let T : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ({ toFun := fun Y ↦ Y.submatrix Fin.castSucc Fin.castSucc,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).toContinuousLinearMap
  change matrixGroupLieDifferential planeOriginalLeviProjection planeOriginalLeviProjection_smooth X =
    T (matrixGroupLieDifferential (planeRealParabolicGroup).subtype
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1 X)
  rw [matrixGroupLieDifferential_apply, matrixGroupLieDifferential_apply]
  have he : (fun g ↦ (planeOriginalLeviProjection g).val) =
      T ∘ (fun g : planeRealParabolicGroup ↦ g.val.val) :=
    funext planeOriginalLeviProjection_val
  rw [he]
  have hc := mfderiv_comp_apply (I := Iₚ) (I' := Iₘ) (I'' := I₂)
    (f := fun g : planeRealParabolicGroup ↦ g.val.val) (g := T) (1 : planeRealParabolicGroup)
    T.mdifferentiableAt ((Units.contMDiff_val.comp
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1).mdifferentiableAt
        (by simp)) X
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  exact hc

/-- Inflation through the actual plane Levi projection, followed by the
original normalized line and plane determinant character. -/
def planeOriginalInducingAction {D : Type*} [AddCommGroup D] [Module ℂ D]
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ) :
    (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ Module.End ℂ D :=
  normalizedParabolicInducingLieAction planeOriginalLeviProjection planeOriginalLeviProjection_smooth
    (planeNormalizedCharacter x t) (planeNormalizedCharacter_smooth x t)
    (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)

/-- The matrix formula for the normalized parabolic action is the
differential of actual Levi inflation and the actual normalizing character. -/
theorem planeOriginalInducingAction_eq {D : Type*} [AddCommGroup D] [Module ℂ D]
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ) :
    planeOriginalInducingAction σ x t =
      (normalizedPlaneInducingAction σ x t).comp planeOriginalParabolicLieEquiv.toLieHom := by
  apply LieHom.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
  | tmul z X =>
    have h (d : D) : planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] X) d =
        normalizedPlaneInducingAction σ x t (planeOriginalParabolicLieEquiv (1 ⊗ₜ[ℝ] X)) d := by
      rw [planeOriginalInducingAction, normalizedParabolicInducingLieAction_real_apply]
      change σ (generalLinearMatrixLieEquiv (1 ⊗ₜ[ℝ]
        LieGroups.homLieDifferential (I := Iₚ) (J := I₂) planeOriginalLeviProjection X)) d + _ = _
      rw [generalLinearMatrixLieEquiv_tmul,
        planeOriginalLeviProjection_differential, planeNormalizedCharacter_differential]
      simp only [one_smul]
      change σ _ d + planeNormalizingDifferential x t _ • d =
        σ (planeBlock _) d + planeNormalizingDifferential x t _ • d
      congr 2
      apply congrArg σ
      change _ = (planeOriginalParabolicLieEquiv (1 ⊗ₜ[ℝ] X)).val.submatrix
        Fin.castSucc Fin.castSucc
      rw [planeOriginalParabolicLieEquiv_tmul, generalLinearMatrixLieEquiv_tmul, one_smul]
      ext i j
      rfl
    have he : planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] X) =
        normalizedPlaneInducingAction σ x t (planeOriginalParabolicLieEquiv (1 ⊗ₜ[ℝ] X)) :=
      LinearMap.ext h
    have hz := congrArg (fun T : Module.End ℂ D ↦ z • T) he
    change planeOriginalInducingAction σ x t (z ⊗ₜ[ℝ] X) =
      normalizedPlaneInducingAction σ x t (planeOriginalParabolicLieEquiv (z ⊗ₜ[ℝ] X))
    simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hz

end ClassicalFPP.SectionFour.RealPlane
