import ClassicalFPP.SectionFourPlaneOriginalInducing

/-! Evaluation of the original normalized induced action in matrix coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ planeRealParabolicGroup
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup (Fin 3) ℝ)

variable {D S : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup S] [Module ℂ S]

/-- The actual general linear tangent action expressed in defining complex
matrix coordinates. -/
def planeOriginalMatrixAction (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) :
    Mat →ₗ⁅ℂ⁆ Module.End ℂ S :=
  Γ.comp (generalLinearMatrixLieEquiv (I := Fin 3)).symm.toLieHom

/-- Parabolic evaluation for the original normalized induced action
implies exactly the parabolic evaluation used in the local coefficient
calculation. The equality of the two inclusions is established above. -/
theorem planeOriginalMatrixAction_evaluation
    (Γ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ S) (ε : S →ₗ[ℂ] D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D) (x t : ℂ)
    (hΓ : ∀ (X : 𝔭) (s : S),
      ε (Γ (1 ⊗ₜ[ℝ]
        LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (planeRealParabolicGroup).subtype X) s) =
          planeOriginalInducingAction σ x t (1 ⊗ₜ[ℝ] X) (ε s))
    (Y : planeParabolic) (s : S) :
    ε (planeOriginalMatrixAction Γ Y.val s) = normalizedPlaneInducingAction σ x t Y (ε s) := by
  let dP := LieGroups.homLieHom (planeRealParabolicGroup).subtype
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype planeRealWeights).1
  have hall (Z : ℂ ⊗[ℝ] 𝔭) :
      ε (Γ (complexificationLieHom dP Z) s) = planeOriginalInducingAction σ x t Z (ε s) := by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [map_add, LinearMap.add_apply, hZ, hZ']
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        map_smul, LinearMap.smul_apply]
      exact congrArg (fun d : D ↦ z • d) (hΓ X s)
  let Z := planeOriginalParabolicLieEquiv.symm Y
  have hi : (generalLinearMatrixLieEquiv (I := Fin 3)).symm Y.val =
      complexificationLieHom dP Z := by
    apply (generalLinearMatrixLieEquiv (I := Fin 3)).injective
    simp only [LieEquiv.coe_toLieHom]
    rw [LieEquiv.apply_symm_apply]
    have h := DFunLike.congr_fun planeOriginalParabolicLieEquiv_inclusion Z
    change (planeOriginalParabolicLieEquiv Z).val =
      generalLinearMatrixLieEquiv (complexificationLieHom dP Z) at h
    simpa only [Z, LieEquiv.apply_symm_apply] using h
  change ε (Γ ((generalLinearMatrixLieEquiv (I := Fin 3)).symm Y.val) s) = _
  rw [hi, hall, planeOriginalInducingAction_eq]
  change normalizedPlaneInducingAction σ x t (planeOriginalParabolicLieEquiv Z) (ε s) = _
  rw [show planeOriginalParabolicLieEquiv Z = Y from LieEquiv.apply_symm_apply _ Y]

end ClassicalFPP.SectionFour.RealPlane
