import ClassicalFPP.SectionSixComplexification
import ClassicalFPP.SectionSixCompactGrading
import ClassicalFPP.SectionSixCoordinates

/-! Canonical paired coordinates for the real signature Lie algebra and
vanishing of the rational bottom-layer shift on its residual Cartan. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

abbrev SignatureRealLieAlgebra := realOrthogonalAlgebra (realOrthogonalSignatureMatrix E I F K)

theorem realSignatureMatrix_transpose :
    (realOrthogonalSignatureMatrix E I F K).transpose = realOrthogonalSignatureMatrix E I F K := by
  simp [realOrthogonalSignatureMatrix, Matrix.fromBlocks_transpose]

theorem realSignatureMatrix_square :
    realOrthogonalSignatureMatrix E I F K * realOrthogonalSignatureMatrix E I F K = 1 := by
  simp [realOrthogonalSignatureMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

def signatureRealCartanInvertible : Invertible (realOrthogonalSignatureMatrix E I F K) :=
  invertibleOfRightInverse _ _ (realSignatureMatrix_square E I F K)

def signatureRealCartan : SignatureRealLieAlgebra E I F K ≃ₗ⁅ℝ⁆ SignatureRealLieAlgebra E I F K :=
  orthogonalFormCongruence (realOrthogonalSignatureMatrix E I F K)
    (realOrthogonalSignatureMatrix E I F K) (realOrthogonalSignatureMatrix E I F K)
    (signatureRealCartanInvertible E I F K) (by
      rw [realSignatureMatrix_transpose, realSignatureMatrix_square, Matrix.one_mul])

theorem signatureRealCartan_val (X : SignatureRealLieAlgebra E I F K) :
    (signatureRealCartan E I F K X).val =
      realOrthogonalSignatureMatrix E I F K * X.val * realOrthogonalSignatureMatrix E I F K := by
  exact orthogonalFormCongruence_val_of_inverse
    (realOrthogonalSignatureMatrix E I F K) (realOrthogonalSignatureMatrix E I F K)
    (realOrthogonalSignatureMatrix E I F K) (signatureRealCartanInvertible E I F K)
    (by rw [realSignatureMatrix_transpose, realSignatureMatrix_square, Matrix.one_mul])
    (realOrthogonalSignatureMatrix E I F K) (realSignatureMatrix_square E I F K) X

theorem signatureRealCartan_eq_neg_transpose (X : SignatureRealLieAlgebra E I F K) :
    (signatureRealCartan E I F K X).val = -X.val.transpose := by
  have h := (mem_skewAdjointMatricesLieSubalgebra (realOrthogonalSignatureMatrix E I F K) X.val).mp X.property
  rw [mem_skewAdjointMatricesSubmodule] at h
  have he := congrArg (fun M ↦ M * realOrthogonalSignatureMatrix E I F K) h
  change X.val.transpose * realOrthogonalSignatureMatrix E I F K * realOrthogonalSignatureMatrix E I F K =
    realOrthogonalSignatureMatrix E I F K * (-X.val) * realOrthogonalSignatureMatrix E I F K at he
  rw [Matrix.mul_assoc, realSignatureMatrix_square, Matrix.mul_one] at he
  rw [signatureRealCartan_val, he]
  simp

theorem signatureRealCartan_involutive : Function.Involutive (signatureRealCartan E I F K) := by
  intro X
  apply Subtype.ext
  rw [signatureRealCartan_eq_neg_transpose, signatureRealCartan_eq_neg_transpose,
    Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

def signatureComplexificationEquiv :
    (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) :=
  (orthogonalComplexificationEquiv (realOrthogonalSignatureMatrix E I F K)).trans
    (orthogonalFormCongruence ((realOrthogonalSignatureMatrix E I F K).map (algebraMap ℝ ℂ))
      (orthogonalSignatureMatrix E I F K) 1 (invertibleOfRightInverse 1 1 (one_mul 1)) (by
        simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
          realOrthogonalSignatureMatrix_map E I F K))

theorem signatureComplexificationEquiv_val (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
    (signatureComplexificationEquiv E I F K z).val =
      (orthogonalComplexificationEquiv (realOrthogonalSignatureMatrix E I F K) z).val := by
  unfold signatureComplexificationEquiv
  rw [LieEquiv.trans_apply, orthogonalFormCongruence_val]
  simp

theorem signatureComplexificationEquiv_tmul_val (c : ℂ) (X : SignatureRealLieAlgebra E I F K) :
    (signatureComplexificationEquiv E I F K (c ⊗ₜ[ℝ] X)).val =
      c • X.val.map (algebraMap ℝ ℂ) := by
  rw [signatureComplexificationEquiv_val, orthogonalComplexificationEquiv_tmul]
  rfl

def signaturePairedComplexificationEquiv :
    (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) :=
  (signatureComplexificationEquiv E I F K).trans (orthogonalCompactLieEquiv E I F K)

theorem signaturePairedComplexificationEquiv_val (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
    (signaturePairedComplexificationEquiv E I F K z).val =
      orthogonalCompactBasisInverse E I F K *
        (orthogonalComplexificationEquiv (realOrthogonalSignatureMatrix E I F K) z).val *
          orthogonalCompactBasis E I F K := by
  unfold signaturePairedComplexificationEquiv
  rw [LieEquiv.trans_apply, orthogonalCompactLieEquiv_val, signatureComplexificationEquiv_val]

theorem signaturePairedComplexificationEquiv_tmul_val (c : ℂ) (X : SignatureRealLieAlgebra E I F K) :
    (signaturePairedComplexificationEquiv E I F K (c ⊗ₜ[ℝ] X)).val =
      orthogonalCompactBasisInverse E I F K * (c • X.val.map (algebraMap ℝ ℂ)) *
        orthogonalCompactBasis E I F K := by
  rw [signaturePairedComplexificationEquiv_val, orthogonalComplexificationEquiv_tmul]
  rfl

theorem signaturePairedComplexificationEquiv_grading (a : I → ℝ) (b : K → ℝ) :
    (signaturePairedComplexificationEquiv E I F K
      (Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)).val =
        Matrix.diagonal (fun i ↦ (signatureCompactWeight E I F K a b i : ℂ)) := by
  rw [signaturePairedComplexificationEquiv_tmul_val]
  change orthogonalCompactBasisInverse E I F K *
    (Complex.I • (signatureRotationMatrix E I F K a b).map (algebraMap ℝ ℂ)) *
      orthogonalCompactBasis E I F K = _
  rw [← signatureGradingMatrix_eq_imaginary_rotation]
  exact signatureGradingMatrix_diagonalization E I F K a b

theorem signatureComplexificationEquiv_cartan (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
    signatureComplexificationEquiv E I F K (complexificationLieEquiv (signatureRealCartan E I F K) z) =
      orthogonalSignatureCartan E I F K (signatureComplexificationEquiv E I F K z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c X =>
    apply Subtype.ext
    rw [complexificationLieEquiv_tmul, signatureComplexificationEquiv_tmul_val,
      orthogonalSignatureCartan_eq_neg_transpose, signatureComplexificationEquiv_tmul_val]
    ext i j
    change c * ((signatureRealCartan E I F K X).val i j : ℂ) = -(c * (X.val j i : ℂ))
    rw [signatureRealCartan_eq_neg_transpose]
    simp

theorem signaturePairedComplexificationEquiv_theta (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
    (signaturePairedComplexificationEquiv E I F K
      (complexificationLieEquiv (signatureRealCartan E I F K) z)).val =
        matrixTheta (orthogonalRowColor E I F K) (signaturePairedComplexificationEquiv E I F K z).val := by
  change (orthogonalCompactLieEquiv E I F K
    (signatureComplexificationEquiv E I F K
      (complexificationLieEquiv (signatureRealCartan E I F K) z))).val =
        matrixTheta (orthogonalRowColor E I F K)
          (orthogonalCompactLieEquiv E I F K (signatureComplexificationEquiv E I F K z)).val
  rw [signatureComplexificationEquiv_cartan]
  exact orthogonalCompactLieEquiv_theta E I F K _

theorem signatureCompactWeight_zero_of_support (a a' : I → ℝ) (b b' : K → ℝ)
    (hI : ∀ i, a i ≠ 0 → a' i = 0) (hK : ∀ i, b i ≠ 0 → b' i = 0)
    (i : OrthogonalCompactIndex E I F K) (hi : signatureCompactWeight E I F K a b i ≠ 0) :
    signatureCompactWeight E I F K a' b' i = 0 := by
  rcases i with (e | i | i) | (f | k | k)
  · exact (hi rfl).elim
  · exact hI i hi
  · exact neg_eq_zero.mpr (hI i (neg_ne_zero.mp hi))
  · exact (hi rfl).elim
  · exact hK k hi
  · exact neg_eq_zero.mpr (hK k (neg_ne_zero.mp hi))

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)
  {D₀ : CompactWeightData P} (C : BottomLayerCartan D₀ Q)

/-- The rational bottom-layer shift is zero on every compact residual
rotation of the actual real signature algebra. No ambient coordinate
equivalence or determinant-weight equality is assumed. -/
theorem signature_bottomLayer_shift_zero
    (hθ : P.theta = signatureRealCartan E I F K)
    (a a' : I → ℝ) (b b' : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (T : D₀.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a' b')
    (hI : ∀ i, a i ≠ 0 → a' i = 0) (hK : ∀ i, b i ≠ 0 → b' i = 0) :
    C.noncompactShift T = 0 := by
  let w := signatureCompactWeight E I F K a b
  let w' := signatureCompactWeight E I F K a' b'
  let f := signaturePairedComplexificationEquiv E I F K
  have hw := signatureCompactWeight_opposite E I F K a b
  have hG : (f (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val =
      Matrix.diagonal (fun i ↦ (w i : ℂ)) := by
    rw [hgrading]
    exact signaturePairedComplexificationEquiv_grading E I F K a b
  have hTheta (z : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) :
      (f (complexificationLieEquiv P.theta z)).val =
        matrixTheta (orthogonalRowColor E I F K) (f z).val := by
    rw [hθ]
    exact signaturePairedComplexificationEquiv_theta E I F K z
  have hd (i) : (w' (orthogonalCompactOpposite E I F K i) : ℂ) = -(w' i : ℂ) := by
    dsimp only [w']
    rw [signatureCompactWeight_opposite, Complex.ofReal_neg]
  have hs (i) (hi : w i ≠ 0) : (w' i : ℂ) = 0 := by
    dsimp only [w, w'] at hi ⊢
    rw [signatureCompactWeight_zero_of_support E I F K a a' b b' hI hK i hi, Complex.ofReal_zero]
  have hTd : (f ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)).val =
      Matrix.diagonal (fun i ↦ (w' i : ℂ)) := by
    rw [hT]
    exact signaturePairedComplexificationEquiv_grading E I F K a' b'
  exact orthogonal_bottomLayer_shift_zero Q (orthogonalCompactOpposite E I F K)
    (orthogonalCompactOpposite_involutive E I F K) w hw (orthogonalRowColor E I F K) f hG hTheta C
    (orthogonalRowColor_opposite E I F K) T (fun i ↦ (w' i : ℂ)) hd hs hTd

end ClassicalFPP.SectionSix
