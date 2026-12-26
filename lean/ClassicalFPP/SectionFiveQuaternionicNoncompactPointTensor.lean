import ClassicalFPP.SectionFiveQuaternionicNoncompactTensorEquiv
import ClassicalFPP.SectionFiveQuaternionicNoncompactAction

/-! The compact product acts on the noncompact tensor space through its
two defining symplectic actions. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra Langlands.RealCoveringGroups Matrix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- Mixed matrix congruence takes a rank-one matrix to the rank-one
matrix formed from the two transformed vectors. -/
theorem siegelMixedCongruence_vecMulVec {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (v : I → ℂ) (w : J → ℂ) :
    siegelMixedCongruence A B (Matrix.vecMulVec v w) =
      Matrix.vecMulVec (A.mulVec v) (B.mulVec w) := by
  change A * Matrix.vecMulVec v w * B.transpose = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Conjugation by a compact block diagonal matrix agrees with the
defining action on a simple noncompact tensor. -/
theorem quaternionicNoncompactTensor_conjugation_tmul
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (A : Matrix.symplecticGroup I ℂ) (B : Matrix.symplecticGroup J ℂ)
    (v : I ⊕ I → ℂ) (w : J ⊕ J → ℂ) :
    let E := quaternionicCompactBlockCoordinates I J
    let T := quaternionicNoncompactTensorEquiv (I := I) (J := J)
    E.symm (Matrix.fromBlocks A.val 0 0 B.val) *
      (T (v ⊗ₜ[ℂ] w)).val *
      E.symm (Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val) =
    (T (A.val.mulVec v ⊗ₜ[ℂ] B.val.mulVec w)).val := by
  intro E T
  rw [quaternionicNoncompactTensorEquiv_tmul,
    quaternionicNoncompactTensorEquiv_tmul,
    quaternionicMixedEmbedding_conjugation]
  rw [siegelMixedCongruence_vecMulVec]

/-- The same conjugation identity holds on the entire tensor product. -/
theorem quaternionicNoncompactTensor_conjugation
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (A : Matrix.symplecticGroup I ℂ) (B : Matrix.symplecticGroup J ℂ)
    (t : (I ⊕ I → ℂ) ⊗[ℂ] (J ⊕ J → ℂ)) :
    let E := quaternionicCompactBlockCoordinates I J
    let T := quaternionicNoncompactTensorEquiv (I := I) (J := J)
    E.symm (Matrix.fromBlocks A.val 0 0 B.val) * (T t).val *
      E.symm (Matrix.fromBlocks (A⁻¹).val 0 0 (B⁻¹).val) =
    (T (TensorProduct.map A.val.mulVecLin B.val.mulVecLin t)).val := by
  intro E T
  induction t using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, Submodule.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
  | add x y hx hy =>
      simpa [map_add, Matrix.mul_add, Matrix.add_mul] using congrArg₂ (· + ·) hx hy
  | tmul v w =>
      simpa only [TensorProduct.map_tmul, Matrix.mulVecLin_apply] using
        quaternionicNoncompactTensor_conjugation_tmul A B v w

end ClassicalFPP.SectionFive
