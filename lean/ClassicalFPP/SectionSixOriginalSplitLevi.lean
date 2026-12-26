import ClassicalFPP.SectionSixSplitRho
import ClassicalFPP.SectionSixSignatureCoordinates
import ClassicalFPP.SectionSixSignatureCentralizer

/-! Actual orthogonal Levi elements from the real rotation centralizer. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def signatureCentralizerRealElement (a : I → ℝ) (b : K → ℝ)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) : SignatureRealLieAlgebra E I F K :=
  ⟨Y.val, Y.property.1⟩

theorem signatureCentralizerRealElement_commutes (a : I → ℝ) (b : K → ℝ)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) :
    ⁅signatureRotation E I F K a b, signatureCentralizerRealElement E I F K a b Y⁆ = 0 := by
  apply Subtype.ext
  exact Y.property.2

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)

theorem signatureCentralizer_mem_original_levi (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) :
    (1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y ∈ Q.l := by
  change _ ∈ Q.l.toSubmodule
  rw [Q.levi_eq_gradingPart]
  apply Submodule.mem_iSup_of_mem (0 : ℂ)
  apply Submodule.mem_iSup_of_mem (show (0 : ℂ).re = 0 from rfl)
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅(Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K),
    (1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y⁆ = 0 • _
  rw [hgrading]
  change (Complex.I * 1) ⊗ₜ[ℝ]
    ⁅signatureRotation E I F K a b, signatureCentralizerRealElement E I F K a b Y⁆ = 0 • _
  rw [signatureCentralizerRealElement_commutes, TensorProduct.tmul_zero, zero_smul]

def signatureCentralizerOriginalLeviElement (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) : Q.l :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y,
    signatureCentralizer_mem_original_levi E I F K Q a b hgrading Y⟩

theorem signatureCentralizerOriginalLeviElement_split
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) (hY : Y.val.transpose = Y.val) :
    complexificationLieEquiv P.theta
      ((signatureCentralizerOriginalLeviElement E I F K Q a b hgrading Y : Q.l) :
        ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      -((signatureCentralizerOriginalLeviElement E I F K Q a b hgrading Y : Q.l) :
        ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) := by
  have hreal : P.theta (signatureCentralizerRealElement E I F K a b Y) =
      -signatureCentralizerRealElement E I F K a b Y := by
    apply Subtype.ext
    rw [hθ, signatureRealCartan_eq_neg_transpose]
    change -Y.val.transpose = -Y.val
    rw [hY]
  change complexificationLieEquiv P.theta
    ((1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y) =
      -((1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y)
  rw [complexificationLieEquiv_tmul, hreal, TensorProduct.tmul_neg]

theorem signature_original_halfTrace_zero_on_symmetric_centralizer
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (Y : orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b)) (hY : Y.val.transpose = Y.val) :
    Q.leviRhoUCharacter (signatureCentralizerOriginalLeviElement E I F K Q a b hgrading Y) = 0 :=
  parabolic_halfTrace_zero_on_split Q _
    (signatureCentralizerOriginalLeviElement_split E I F K Q hθ a b hgrading Y hY)

theorem realification_selfAdjoint_transpose {J : Type*} [Fintype J] [DecidableEq J]
    (X : Matrix J J ℂ) (hX : star X = X) :
    (complexMatrixRealification X).transpose = complexMatrixRealification X := by
  rw [← complexMatrixRealification_star, hX]

end ClassicalFPP.SectionSix
