import ClassicalFPP.SectionSixSignatureMatrices
import ClassicalFPP.SectionSixCoordinates

/-! Vanishing of the rational bottom-layer shift on the residual Cartan. -/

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
