import ClassicalFPP.RealMatrixComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential

/-! The inverse-transpose involution of the original real general linear group. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "MR" => Matrix (Fin n) (Fin n) ℝ

local notation "GL" => Matrix.GeneralLinearGroup (Fin n) ℝ
local notation "Iₘ" => 𝓘(ℝ, MR)
local notation "𝔤" => GroupLieAlgebra Iₘ GL

private def inverseTransposeUnit (g : GL) : GL where
  val := g.inv.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]

/-- The involution `g ↦ (g⁻¹)ᵀ` of the actual real general linear group. -/
def generalLinearInverseTranspose : MulAut GL where
  toFun := inverseTransposeUnit
  invFun := inverseTransposeUnit
  left_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val
  right_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val
  map_mul' g h := by apply Units.ext; exact Matrix.transpose_mul h.inv g.inv

@[simp] theorem generalLinearInverseTranspose_val (g : GL) :
    (generalLinearInverseTranspose g).val = g.inv.transpose := rfl

/-- Inverse transpose is smooth in the original general linear atlas. -/
theorem generalLinearInverseTranspose_smooth :
    ContMDiff Iₘ Iₘ ∞ (generalLinearInverseTranspose (n := n)) := by
  let T : MR →L[ℝ] MR :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff Iₘ Iₘ ∞ (T ∘ Units.val ∘ Inv.inv)
  exact T.contMDiff.comp (Units.contMDiff_val.comp (contMDiff_inv Iₘ ∞))

/-- The actual tangent differential of inverse transpose is negative
transpose in the defining real matrix coordinates. -/
theorem generalLinearInverseTranspose_differential (X : 𝔤) :
    LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := Iₘ) (J := Iₘ)
        generalLinearInverseTranspose.toMonoidHom X) =
      -(LieGroups.unitsLieAlgebraEquiv X).transpose := by
  let v : GL → MR := Units.val
  let f : GL → GL := fun g ↦ generalLinearInverseTranspose.toMonoidHom g
  let T : MR →L[ℝ] MR :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have h := mfderiv_comp_inv_linear (I := Iₘ) v Units.contMDiff_val T f
    generalLinearInverseTranspose_smooth (map_one generalLinearInverseTranspose.toMonoidHom)
    (fun _ ↦ rfl) X
  have he (Y : 𝔤) : LieGroups.unitsLieAlgebraEquiv Y = (mfderiv Iₘ Iₘ v 1) Y :=
    DFunLike.congr_fun (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := MR)) Y
  change LieGroups.unitsLieAlgebraEquiv ((mfderiv Iₘ Iₘ f 1) X) = _
  rw [he, he]
  exact h

/-- The same differential comparison holds on the entire complexified
tangent algebra, with the original defining matrix identification. -/
theorem generalLinearInverseTranspose_complexified (Z : ℂ ⊗[ℝ] 𝔤) :
    generalLinearMatrixLieEquiv
      (complexificationLieHom (LieGroups.homLieHom generalLinearInverseTranspose.toMonoidHom
        generalLinearInverseTranspose_smooth) Z) =
      -(generalLinearMatrixLieEquiv Z).transpose := by
  have hn (A : MR) : realMatrixLieInclusion (-A.transpose) =
      -(realMatrixLieInclusion A).transpose := by ext i j; simp
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ', Matrix.transpose_add, neg_add]
  | tmul z X =>
    change generalLinearMatrixLieEquiv (z ⊗ₜ[ℝ]
      LieGroups.homLieDifferential (I := Iₘ) (J := Iₘ) generalLinearInverseTranspose.toMonoidHom X) =
        -(generalLinearMatrixLieEquiv (z ⊗ₜ[ℝ] X)).transpose
    rw [generalLinearMatrixLieEquiv_tmul, generalLinearInverseTranspose_differential,
      generalLinearMatrixLieEquiv_tmul, hn, Matrix.transpose_smul, smul_neg]

end ClassicalFPP.MatrixNormalization
