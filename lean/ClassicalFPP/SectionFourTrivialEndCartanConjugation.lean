import ClassicalFPP.SectionFourTrivialEndCayleyCoordinates
import ClassicalFPP.SplitSymplecticEndLieCovariance

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

section QuarterTurn

variable (I : Type*) [Fintype I] [DecidableEq I]

local notation "𝓜" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "𝟙I" => (1 : Matrix I I ℂ)

/-- The native simultaneous quarter turn in the compact Cartan
coordinates of the end block. -/
def endCompactQuarterTurn : 𝓜 :=
  Matrix.fromBlocks ((-Complex.I) • 𝟙I) 0 0 (Complex.I • 𝟙I)

theorem endCayley_quarterTurn :
    endCayleyMatrix I * Matrix.J I ℂ = endCompactQuarterTurn I * endCayleyMatrix I := by
  unfold endCayleyMatrix endCompactQuarterTurn
  change Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks 0 (-𝟙I) 𝟙I 0 =
    Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← neg_smul]
  congr 1 <;> congr 1 <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem endCayley_quarterTurn_conjugate :
    endCayleyMatrix I * Matrix.J I ℂ * endCayleyInverse I = endCompactQuarterTurn I := by
  rw [endCayley_quarterTurn, Matrix.mul_assoc, endCayley_mul_inverse, Matrix.mul_one]

theorem endCompactQuarterTurn_sq : endCompactQuarterTurn I * endCompactQuarterTurn I = -1 := by
  rw [show (1 : 𝓜) = Matrix.fromBlocks 𝟙I 0 0 𝟙I from Matrix.fromBlocks_one.symm]
  simp only [endCompactQuarterTurn, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, neg_mul, mul_neg, neg_neg,
    Complex.I_mul_I, neg_one_smul, smul_zero, neg_zero]

private theorem endCompactQuarterTurn_form :
    (endCompactQuarterTurn I).transpose * Matrix.J I ℂ * endCompactQuarterTurn I = Matrix.J I ℂ := by
  simp only [endCompactQuarterTurn, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, smul_smul,
    neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_one_smul, one_smul, smul_zero, neg_zero]

@[instance_reducible] private def endCompactQuarterTurn_invertible :
    Invertible (endCompactQuarterTurn I) :=
  invertibleOfLeftInverse _ (-endCompactQuarterTurn I)
    (by rw [Matrix.neg_mul, endCompactQuarterTurn_sq, neg_neg])

/-- The full compact quarter turn acts algebraically on the end Lie
algebra. -/
def endCompactQuarterTurnLieEquiv :
    LieAlgebra.Symplectic.sp I ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ :=
  SectionSix.orthogonalFormCongruence (Matrix.J I ℂ) (Matrix.J I ℂ) (endCompactQuarterTurn I)
    (endCompactQuarterTurn_invertible I) (endCompactQuarterTurn_form I)

theorem endCompactQuarterTurnLieEquiv_matrix (X : LieAlgebra.Symplectic.sp I ℂ) :
    (endCompactQuarterTurnLieEquiv I X).val =
      (-endCompactQuarterTurn I) * X.val * endCompactQuarterTurn I :=
  SectionSix.orthogonalFormCongruence_val_of_inverse _ _ _ _
    (endCompactQuarterTurn_form I) _
    (by rw [Matrix.neg_mul,endCompactQuarterTurn_sq,neg_neg]) X

/-- The simultaneous quarter turn fixes the diagonal compact
algebra. -/
theorem endCompactQuarterTurn_compactBlock (Y : Matrix I I ℂ) :
    endCompactQuarterTurn I * compactBlock Y * (-endCompactQuarterTurn I) = compactBlock Y := by
  simp only [endCompactQuarterTurn, compactBlock, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    neg_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, ← neg_smul]
  congr 1 <;> simp [Complex.I_sq]

/-- On the upper symmetric matrices in compact Cartan coordinates,
the simultaneous quarter turn acts by minus one. -/
theorem endCompactQuarterTurn_upperRight (Y : Matrix I I ℂ) :
    endCompactQuarterTurn I * Matrix.fromBlocks 0 Y 0 0 * (-endCompactQuarterTurn I) =
      -Matrix.fromBlocks 0 Y 0 0 := by
  simp only [endCompactQuarterTurn, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    neg_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, ← neg_smul, neg_neg]
  congr 1 <;> simp [Complex.I_mul_I]

theorem endCompactQuarterTurnLieEquiv_compactBlock (Y : Matrix I I ℂ) :
    endCompactQuarterTurnLieEquiv I ⟨compactBlock Y,compactBlock_mem_symplectic Y⟩ =
      ⟨compactBlock Y,compactBlock_mem_symplectic Y⟩ := by
  apply Subtype.ext
  rw [endCompactQuarterTurnLieEquiv_matrix]
  exact (by simpa only [Matrix.neg_mul,Matrix.mul_neg] using endCompactQuarterTurn_compactBlock I Y)

end QuarterTurn

theorem endCompactQuarterTurnLieEquiv_upperRight
    (I : Type*) [Fintype I] [LinearOrder I]
    (Y : ClassicalFPP.SectionFour.symmetricMatrices I) :
    endCompactQuarterTurnLieEquiv I (upperRightSymmetricLieMap (I := I) Y) =
      -upperRightSymmetricLieMap (I := I) Y := by
  apply Subtype.ext
  rw [endCompactQuarterTurnLieEquiv_matrix, upperRightSymmetricLieMap_apply]
  change (-endCompactQuarterTurn I) * upperRight Y.val * endCompactQuarterTurn I =
    -upperRight Y.val
  simpa only [upperRight, Matrix.neg_mul, Matrix.mul_neg] using
    endCompactQuarterTurn_upperRight I ((2 : ℂ) • Y.val)

/-- A full end quarter turn is the product of the commuting quarter
turns on the active line and its residual complement. The resulting
conjugation identity relates the signed target chart to the full
end chart. -/
theorem endQuarterTurn_split_conjugation {R : Type*} [Monoid R]
    (qLine qResidual : Rˣ) (X : R) :
    qResidual.val * ((qLine * qResidual)⁻¹.val * X * (qLine * qResidual).val) *
      qResidual⁻¹.val = qLine⁻¹.val * X * qLine.val := by
  simp only [_root_.mul_inv_rev, Units.val_mul]
  calc
    _ = (qResidual.val * qResidual⁻¹.val) *
        (qLine⁻¹.val * X * qLine.val) * (qResidual.val * qResidual⁻¹.val) := by
      simp only [mul_assoc]
    _ = _ := by rw [qResidual.mul_inv,one_mul,mul_one]

end ClassicalFPP.SplitSymplecticEnd
