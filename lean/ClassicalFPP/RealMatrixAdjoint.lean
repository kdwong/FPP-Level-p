import ClassicalFPP.RealMatrixComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

/-! The actual complexified general linear adjoint action in defining matrix coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n K : Type*} [Fintype n] [DecidableEq n] [Group K]

local notation "MR" => Matrix n n ℝ
local notation "MC" => Matrix n n ℂ
local notation "Iₘ" => 𝓘(ℝ, MR)
local notation "𝔤" => GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup n ℝ)

theorem generalLinearMatrixLieEquiv_complexifiedAdjoint
    (i : K →* Matrix.GeneralLinearGroup n ℝ) (g : K) (Z : ℂ ⊗[ℝ] 𝔤) :
    generalLinearMatrixLieEquiv (complexifiedGroupAdjoint (I := Iₘ) i g Z) =
      realMatrixLieInclusion (i g).val * generalLinearMatrixLieEquiv Z *
        realMatrixLieInclusion ((i g)⁻¹).val := by
  have hm (A B : MR) : realMatrixLieInclusion (A * B) =
      realMatrixLieInclusion A * realMatrixLieInclusion B :=
    map_mul ((Algebra.ofId ℝ ℂ).mapMatrix) A B
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hZ, hZ']
  | tmul z X =>
    rw [complexifiedGroupAdjoint_tmul, generalLinearMatrixLieEquiv_tmul,
      unitsLieAlgebraEquiv_lieAdjoint, generalLinearMatrixLieEquiv_tmul, hm, hm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

end ClassicalFPP.MatrixNormalization
