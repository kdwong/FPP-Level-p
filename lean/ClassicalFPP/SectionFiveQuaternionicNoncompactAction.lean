import ClassicalFPP.SectionFiveQuaternionicNoncompact
import ClassicalFPP.SectionFiveQuaternionicSiegelRadical

/-! Compact Lie and group equivariance of the full noncompact tensor identification. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Matrix LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "Idx" => (I ⊕ J) ⊕ (I ⊕ J)
local notation "E" => quaternionicCompactBlockCoordinates I J
local notation "Rect" => Matrix (I ⊕ I) (J ⊕ J) ℂ

private theorem symplectic_J_mul {L : Type*} [Fintype L] [DecidableEq L]
    (A : LieAlgebra.Symplectic.sp L ℂ) : Matrix.J L ℂ * A.val = -A.val.transpose * Matrix.J L ℂ := by
  have h := A.property
  change A.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J L ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at h
  simpa only [Matrix.neg_mul] using
    (show Matrix.J L ℂ * A.val = -(A.val.transpose * Matrix.J L ℂ) by
      simpa only [Matrix.mul_neg, neg_neg] using (congrArg Neg.neg h).symm)

theorem quaternionicMixedEmbedding_lie
    (A : LieAlgebra.Symplectic.sp I ℂ) (B : LieAlgebra.Symplectic.sp J ℂ) (X : Rect) :
    ⁅quaternionicCompactBlockLieHom I J (A, B), quaternionicMixedEmbedding X⁆ =
      quaternionicMixedEmbedding (siegelMixedAction A.val B.val X) := by
  apply Subtype.ext
  change (E).symm (Matrix.fromBlocks A.val 0 0 B.val) * (E).symm _ -
    (E).symm _ * (E).symm (Matrix.fromBlocks A.val 0 0 B.val) = (E).symm _
  apply (E).injective
  simp only [map_sub, map_mul, AlgEquiv.apply_symm_apply]
  simp [siegelMixedAction, Matrix.fromBlocks_multiply,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, symplectic_J_mul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, add_comm]

private theorem symplectic_J_inv {L : Type*} [Fintype L] [DecidableEq L]
    (A : Matrix.symplecticGroup L ℂ) : Matrix.J L ℂ * (A⁻¹).val = A.val.transpose * Matrix.J L ℂ := by
  have h := SymplecticGroup.mem_iff'.mp A.property
  have hi : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  simpa only [Matrix.mul_assoc, hi, Matrix.mul_one] using
    (congrArg (fun M ↦ M * (A⁻¹).val) h).symm

theorem quaternionicMixedEmbedding_conjugation
    (A : Matrix.symplecticGroup I ℂ) (B : Matrix.symplecticGroup J ℂ) (X : Rect) :
    (E).symm (Matrix.fromBlocks A.val 0 0 B.val) * (quaternionicMixedEmbedding X).val *
      (E).symm (Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val) =
      (quaternionicMixedEmbedding (siegelMixedCongruence A.val B.val X)).val := by
  apply (E).injective
  change E ((E).symm _ * (E).symm _ * (E).symm _) = E ((E).symm _)
  simp only [map_mul, AlgEquiv.apply_symm_apply]
  simp [siegelMixedCongruence, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.mul_assoc, symplectic_J_inv]

theorem quaternionicNoncompactTensorEquiv_lie
    (A : LieAlgebra.Symplectic.sp I ℂ) (B : LieAlgebra.Symplectic.sp J ℂ)
    (v : I ⊕ I → ℂ) (w : J ⊕ J → ℂ) :
    ⁅quaternionicCompactBlockLieHom I J (A, B),
      (quaternionicNoncompactTensorEquiv (v ⊗ₜ[ℂ] w)).val⁆ =
      (quaternionicNoncompactTensorEquiv
        ((A.val.mulVec v) ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] (B.val.mulVec w))).val := by
  rw [map_add]
  simp only [Submodule.coe_add, quaternionicNoncompactTensorEquiv_tmul]
  rw [quaternionicMixedEmbedding_lie, ← map_add]
  congr 1
  change A.val * Matrix.vecMulVec v w + Matrix.vecMulVec v w * B.val.transpose = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  rw [Matrix.vecMul_transpose]

end ClassicalFPP.SectionFive
