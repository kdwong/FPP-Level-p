import ClassicalFPP.SectionFourPlaneCompactGroup
import ClassicalFPP.TypeAOrthogonalTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic

/-! The matrix tangent of rotations in the orthogonal plane and conjugation by reflection. -/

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
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

private def circleRotation : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num)⟩

private def circleLieEquiv : GroupLieAlgebra Iₒ O₂ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  (exists_typeAOrthogonal_matrixLieEquiv (0 : Fin 2)).choose

private theorem circleLieEquiv_matrix (X : GroupLieAlgebra Iₒ O₂) :
    (circleLieEquiv X).val = LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₒ) (J := I₂) (O₂).subtype X) :=
  (exists_typeAOrthogonal_matrixLieEquiv (0 : Fin 2)).choose_spec X

/-- The original circle tangent whose defining matrix velocity is L₀₁. -/
def planeOriginalCircleTangent : GroupLieAlgebra Iₒ O₂ := circleLieEquiv.symm circleRotation

theorem planeOriginalCircleTangent_matrix :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₒ) (J := I₂) (O₂).subtype planeOriginalCircleTangent) =
      !![0, 1; -1, 0] := by
  rw [← circleLieEquiv_matrix]
  exact congrArg Subtype.val (circleLieEquiv.apply_symm_apply circleRotation)

private theorem planeOriginalPlaneReflection_inv :
    planeOriginalPlaneReflection.val.inv = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem planeOriginalPlaneReflection_square :
    planeOriginalPlaneReflection * planeOriginalPlaneReflection = 1 := by
  apply Subtype.ext
  apply Units.ext
  change planeOriginalPlaneReflection.val.val * planeOriginalPlaneReflection.val.val = 1
  rw [planeOriginalPlaneReflection_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]

/-- The actual reflection reverses the actual circle tangent. -/
theorem planeOriginalPlaneReflection_adjoint :
    LieGroups.lieAdjoint (I := Iₒ) planeOriginalPlaneReflection planeOriginalCircleTangent =
      -planeOriginalCircleTangent := by
  apply circleLieEquiv.injective
  change circleLieEquiv (LieGroups.lieAdjoint (I := Iₒ)
    planeOriginalPlaneReflection planeOriginalCircleTangent) =
      circleLieEquiv (-planeOriginalCircleTangent)
  rw [map_neg]
  apply Subtype.ext
  change (circleLieEquiv (LieGroups.lieAdjoint (I := Iₒ)
    planeOriginalPlaneReflection planeOriginalCircleTangent)).val =
      -(circleLieEquiv planeOriginalCircleTangent).val
  rw [circleLieEquiv_matrix, circleLieEquiv_matrix,
    LieGroups.homLieDifferential_adjoint (O₂).subtype (contMDiff_typeAOrthogonal_subtype 0),
    unitsLieAlgebraEquiv_lieAdjoint, planeOriginalCircleTangent_matrix]
  change planeOriginalPlaneReflection.val.val * !![0, 1; -1, 0] *
    planeOriginalPlaneReflection.val.inv = -!![0, 1; -1, 0]
  rw [planeOriginalPlaneReflection_val, planeOriginalPlaneReflection_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]

/-- Every actual circle tangent is a real multiple of the original
standard circle generator. -/
theorem planeOriginalCircleTangent_spans (X : GroupLieAlgebra Iₒ O₂) :
    ∃ a : ℝ, X = a • planeOriginalCircleTangent := by
  let M := circleLieEquiv X
  have ht := (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ M.val).mp M.property
  have h00 : M.val 0 0 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) ht
    change M.val 0 0 = -M.val 0 0 at h
    linarith
  have h11 : M.val 1 1 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) ht
    change M.val 1 1 = -M.val 1 1 at h
    linarith
  have h10 : M.val 1 0 = -M.val 0 1 :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) ht
  refine ⟨M.val 0 1, ?_⟩
  apply circleLieEquiv.injective
  rw [map_smul]
  change M = M.val 0 1 • circleLieEquiv (circleLieEquiv.symm circleRotation)
  rw [circleLieEquiv.apply_symm_apply]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleRotation, h00, h11, h10]

end ClassicalFPP.SectionFour.RealPlane
