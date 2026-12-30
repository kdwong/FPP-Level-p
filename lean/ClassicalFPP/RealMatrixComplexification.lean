import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LieGroups.LinearLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Matrix.Normed

/-! The complexification of the actual real general linear Lie algebra.

The comparison sends `z ⊗ X` to the complex matrix `z dρ(X)`, where `ρ`
is the defining real matrix representation. The defining formula is
retained for comparison of parabolic and compact inclusions.
-/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "MR" => Matrix I I ℝ
local notation "MC" => Matrix I I ℂ

/-- Inclusion of real matrices in the complex matrix Lie algebra. -/
def realMatrixLieInclusion : MR →ₗ⁅ℝ⁆ MC :=
  (Algebra.ofId ℝ ℂ).mapMatrix.toLieHom

@[simp] theorem realMatrixLieInclusion_apply (X : MR) (i j : I) :
    realMatrixLieInclusion X i j = (X i j : ℂ) := rfl

/-- Scalar extension of the real matrix inclusion. -/
def realMatrixComplexificationMap : (ℂ ⊗[ℝ] MR) →ₗ⁅ℂ⁆ MC where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (MR →ₗ[ℝ] MC)).flip realMatrixLieInclusion.toLinearMap)
  map_lie' {x y} := by
    let f : (ℂ ⊗[ℝ] MR) →ₗ[ℂ] MC := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (MR →ₗ[ℝ] MC)).flip realMatrixLieInclusion.toLinearMap)
    have hf (z : ℂ) (X : MR) : f (z ⊗ₜ[ℝ] X) = z • realMatrixLieInclusion X := by
      simp [f]
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [add_lie, map_add, map_add, add_lie, hx, hx']
    | tmul z X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (z ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | add y y' hy hy' => rw [lie_add (z ⊗ₜ[ℝ] X) y y', map_add, map_add, lie_add, hy, hy']
      | tmul w Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf,
          realMatrixLieInclusion.map_lie, smul_lie, lie_smul, smul_smul, mul_comm]

@[simp] theorem realMatrixComplexificationMap_tmul (z : ℂ) (X : MR) :
    realMatrixComplexificationMap (z ⊗ₜ[ℝ] X) = z • realMatrixLieInclusion X := by
  change (TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (MR →ₗ[ℝ] MC)).flip realMatrixLieInclusion.toLinearMap))
      (z ⊗ₜ[ℝ] X) = _
  simp

theorem realMatrixComplexificationMap_bijective :
    Function.Bijective (realMatrixComplexificationMap (I := I)) := by
  constructor
  · apply (injective_iff_map_eq_zero realMatrixComplexificationMap).mpr
    intro x hx
    let X := complexificationPart Complex.reLm x
    let Y := complexificationPart Complex.imLm x
    have he : x = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts x
    rw [he, map_add, realMatrixComplexificationMap_tmul,
      realMatrixComplexificationMap_tmul, one_smul] at hx
    have hX : X = 0 := by
      ext i j
      have h := congrArg (fun Z : MC ↦ (Z i j).re) hx
      simpa [realMatrixLieInclusion, Complex.mul_re] using h
    have hY : Y = 0 := by
      ext i j
      have h := congrArg (fun Z : MC ↦ (Z i j).im) hx
      simpa [realMatrixLieInclusion, Complex.mul_im] using h
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro Z
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (fun i j ↦ (Z i j).re) +
      Complex.I ⊗ₜ[ℝ] (fun i j ↦ (Z i j).im), ?_⟩
    rw [map_add, realMatrixComplexificationMap_tmul, realMatrixComplexificationMap_tmul, one_smul]
    ext i j
    apply Complex.ext <;> simp [realMatrixLieInclusion, Complex.mul_re, Complex.mul_im]

def realMatrixComplexification : (ℂ ⊗[ℝ] MR) ≃ₗ⁅ℂ⁆ MC :=
  LieEquiv.ofBijective realMatrixComplexificationMap realMatrixComplexificationMap_bijective

@[simp] theorem realMatrixComplexification_tmul (z : ℂ) (X : MR) :
    realMatrixComplexification (z ⊗ₜ[ℝ] X) = z • realMatrixLieInclusion X :=
  realMatrixComplexificationMap_tmul z X

local notation "Iₘ" => 𝓘(ℝ, MR)

/-- The actual complexified general linear Lie algebra in defining matrix
coordinates, using the differential of the inclusion in real matrices. -/
def generalLinearMatrixLieEquiv :
    (ℂ ⊗[ℝ] GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup I ℝ)) ≃ₗ⁅ℂ⁆ MC :=
  (complexificationLieEquiv (LieGroups.unitsLieAlgebraEquiv (A := MR))).trans realMatrixComplexification

@[simp] theorem generalLinearMatrixLieEquiv_tmul (z : ℂ)
    (X : GroupLieAlgebra Iₘ (Matrix.GeneralLinearGroup I ℝ)) :
    generalLinearMatrixLieEquiv (z ⊗ₜ[ℝ] X) =
      z • realMatrixLieInclusion (LieGroups.unitsLieAlgebraEquiv X) := by
  rw [generalLinearMatrixLieEquiv, LieEquiv.trans_apply, complexificationLieEquiv_tmul,
    realMatrixComplexification_tmul]

end ClassicalFPP.MatrixNormalization
