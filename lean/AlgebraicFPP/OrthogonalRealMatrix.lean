import AlgebraicFPP.OrthogonalRealEntries
import AlgebraicFPP.OrthogonalAxisScale
import AlgebraicFPP.IsotropicNormalization

/-! The original real conjugation in the normalized paired coordinates. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
local notation "opp" => orthogonalCompactOpposite E I F K

open IsotropicRescaling
open scoped Matrix
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "J" => OrthogonalCompactIndex E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K
local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "σ" => complexificationConjugation (g₀)
local notation "θ" => complexificationLieEquiv (signatureRealCartan E I F K)
local notation "a₀" => signatureLength E I F K
local notation "col" => orthogonalRowColor E I F K

theorem signature_real_adjoint (X : ℂ ⊗[ℝ] g₀) :
    ((Φ) ((σ) X)).val = -((Φ) ((θ) X)).valᴴ := by
  rw [signatureComplexificationEquiv_cartan,orthogonalSignatureCartan_eq_neg_transpose]
  ext i j
  rw [signature_real_entry,Matrix.neg_apply,Matrix.conjTranspose_apply,
    Matrix.neg_apply,Matrix.transpose_apply,star_neg,neg_neg]
  rfl

theorem signature_normalized_conjugation (X : ℂ ⊗[ℝ] g₀) :
    rescale (a₀) ((φ) ((σ) X)).val =
      -(matrixTheta (col) (rescale (a₀) ((φ) X).val))ᴴ := by
  have ht : rescale (a₀) ((φ) ((θ) X)).val =
      matrixTheta (col) (rescale (a₀) ((φ) X).val) := by
    rw [signaturePairedComplexificationEquiv_theta]
    exact matrixLie_theta (a₀) (col) _
  rw [← ht]
  rw [signaturePairedComplexificationEquiv_val,signaturePairedComplexificationEquiv_val,
    ← signatureComplexificationEquiv_val,← signatureComplexificationEquiv_val]
  exact rescale_conjugation (a₀) _ _ _ _ (signatureLength_real E I F K)
    (orthogonalCompactBasis_adjoint E I F K) (signature_real_adjoint E I F K X)

end ClassicalFPP.SectionSix
