import ClassicalFPP.SectionSixMatrixParts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! The complexification of the actual real orthogonal matrix Lie algebra. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

def orthogonalScalarExtensionLinear (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] realOrthogonalAlgebra D) →ₗ[ℂ] Matrix J J ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (realOrthogonalAlgebra D →ₗ[ℝ] Matrix J J ℂ)).flip
      (realOrthogonalInclusion D).toLinearMap)

theorem orthogonalScalarExtensionLinear_tmul (D : Matrix J J ℝ) (c : ℂ)
    (X : realOrthogonalAlgebra D) :
    orthogonalScalarExtensionLinear D (c ⊗ₜ[ℝ] X) = c • realOrthogonalInclusion D X := by
  simp [orthogonalScalarExtensionLinear]

def orthogonalScalarExtension (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] realOrthogonalAlgebra D) →ₗ⁅ℂ⁆ Matrix J J ℂ where
  toLinearMap := orthogonalScalarExtensionLinear D
  map_lie' {x y} := by
    change orthogonalScalarExtensionLinear D ⁅x, y⁆ =
      ⁅orthogonalScalarExtensionLinear D x, orthogonalScalarExtensionLinear D y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul,
          orthogonalScalarExtensionLinear_tmul, orthogonalScalarExtensionLinear_tmul,
          orthogonalScalarExtensionLinear_tmul, (realOrthogonalInclusion D).map_lie,
          smul_lie, lie_smul, smul_smul]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

theorem orthogonalScalarExtension_mem (D : Matrix J J ℝ)
    (z : ℂ ⊗[ℝ] realOrthogonalAlgebra D) :
    orthogonalScalarExtension D z ∈ complexOrthogonalAlgebra D := by
  change orthogonalScalarExtensionLinear D z ∈ complexOrthogonalAlgebra D
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (complexOrthogonalAlgebra D).zero_mem
  | tmul c X =>
    rw [orthogonalScalarExtensionLinear_tmul]
    exact (complexOrthogonalAlgebra D).smul_mem c (realOrthogonalInclusion_mem D X)
  | add x y hx hy => rw [map_add]; exact (complexOrthogonalAlgebra D).add_mem hx hy

def orthogonalComplexificationMap (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] realOrthogonalAlgebra D) →ₗ⁅ℂ⁆ complexOrthogonalAlgebra D where
  toFun z := ⟨orthogonalScalarExtension D z, orthogonalScalarExtension_mem D z⟩
  map_add' x y := Subtype.ext ((orthogonalScalarExtension D).map_add x y)
  map_smul' c z := Subtype.ext ((orthogonalScalarExtension D).map_smul c z)
  map_lie' {x y} := Subtype.ext ((orthogonalScalarExtension D).map_lie x y)

theorem orthogonalComplexificationMap_tmul (D : Matrix J J ℝ) (c : ℂ)
    (X : realOrthogonalAlgebra D) :
    orthogonalComplexificationMap D (c ⊗ₜ[ℝ] X) = orthogonalComplexScalar D c X := by
  apply Subtype.ext
  exact orthogonalScalarExtensionLinear_tmul D c X

theorem orthogonalComplexificationMap_bijective (D : Matrix J J ℝ) :
    Function.Bijective (orthogonalComplexificationMap D) := by
  constructor
  · apply (injective_iff_map_eq_zero (orthogonalComplexificationMap D)).mpr
    intro z hz
    let X := complexificationPart Complex.reLm z
    let Y := complexificationPart Complex.imLm z
    have he : z = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts z
    rw [he, map_add, orthogonalComplexificationMap_tmul, orthogonalComplexificationMap_tmul] at hz
    have hX := congrArg (orthogonalMatrixPart D Complex.reLm) hz
    have hY := congrArg (orthogonalMatrixPart D Complex.imLm) hz
    simp only [orthogonalMatrixPart_add, orthogonalMatrixPart_scalar, orthogonalMatrixPart_zero] at hX hY
    have hX' : X = 0 := by simpa using hX
    have hY' : Y = 0 := by simpa using hY
    rw [he, hX', hY', TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro N
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] orthogonalMatrixPart D Complex.reLm N +
      Complex.I ⊗ₜ[ℝ] orthogonalMatrixPart D Complex.imLm N, ?_⟩
    rw [map_add, orthogonalComplexificationMap_tmul, orthogonalComplexificationMap_tmul]
    exact orthogonal_matrix_eq_real_add_imag D N

/-- The canonical Lie equivalence sends `c ⊗ X` to the entrywise matrix `cX`. -/
def orthogonalComplexificationEquiv (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] realOrthogonalAlgebra D) ≃ₗ⁅ℂ⁆ complexOrthogonalAlgebra D :=
  LieEquiv.ofBijective (orthogonalComplexificationMap D) (orthogonalComplexificationMap_bijective D)

theorem orthogonalComplexificationEquiv_tmul (D : Matrix J J ℝ) (c : ℂ)
    (X : realOrthogonalAlgebra D) :
    orthogonalComplexificationEquiv D (c ⊗ₜ[ℝ] X) = orthogonalComplexScalar D c X :=
  orthogonalComplexificationMap_tmul D c X

theorem orthogonalComplexificationEquiv_part (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ)
    (z : ℂ ⊗[ℝ] realOrthogonalAlgebra D) :
    orthogonalMatrixPart D p (orthogonalComplexificationEquiv D z) = complexificationPart p z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, orthogonalMatrixPart_zero, map_zero]
  | tmul c X =>
    rw [orthogonalComplexificationEquiv_tmul, orthogonalMatrixPart_scalar, complexificationPart_tmul]
  | add x y hx hy => rw [map_add, orthogonalMatrixPart_add, map_add, hx, hy]

end ClassicalFPP.SectionSix
