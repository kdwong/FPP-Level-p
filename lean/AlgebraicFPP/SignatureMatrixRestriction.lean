import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalRealMatrix

/-! Restriction to paired submatrices commutes with both real involutions. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open IsotropicRescaling CompactFactor

section Matrices

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {a : J → ℂˣ} {b : I → ℂˣ} {c : J → Bool} {d : I → Bool} {j : I → J}

theorem submatrix_theta (hc : ∀ i, c (j i) = d i) (M : Matrix J J ℂ) :
    (matrixTheta c M).submatrix j j = matrixTheta d (M.submatrix j j) := by
  ext i k
  simp only [submatrix_apply,matrixTheta,hc]

private theorem submatrix_scale (ha : ∀ i, a (j i) = b i) (M : Matrix J J ℂ) :
    (rescale a M).submatrix j j = rescale b (M.submatrix j j) := by
  ext i k
  simp only [submatrix_apply,rescale_apply,ratio,ha]

private theorem real_submatrix (hc : ∀ i, c (j i) = d i) (ha : ∀ i, a (j i) = b i)
    {X Z : Matrix J J ℂ} {Y W : Matrix I I ℂ}
    (hX : rescale a Z = -(matrixTheta c (rescale a X))ᴴ)
    (hY : rescale b W = -(matrixTheta d (rescale b Y))ᴴ)
    (he : X.submatrix j j = Y) : Z.submatrix j j = W := by
  have hs : rescale b (Z.submatrix j j) = rescale b W := by
    rw [← submatrix_scale ha, hX, hY, ← he, ← submatrix_scale ha, ← submatrix_theta hc]
    rfl
  exact (rescale_cancel b _).symm.trans ((congrArg (rescale b⁻¹) hs).trans (rescale_cancel b _))

end Matrices

variable {E I F K R T : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  {j : OrthogonalCompactIndex E R F T → OrthogonalCompactIndex E I F K}
local notation "J" => OrthogonalCompactIndex E I F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "l₀" => SignatureRealLieAlgebra E R F T
local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "ψ" => signaturePairedComplexificationEquiv E R F T
local notation "c₀" => orthogonalRowColor E I F K
local notation "c₁" => orthogonalRowColor E R F T
local notation "a₀" => signatureLength E I F K
local notation "a₁" => signatureLength E R F T
local notation "θ" => complexificationLieEquiv (signatureRealCartan E I F K)
local notation "θ₁" => complexificationLieEquiv (signatureRealCartan E R F T)

variable {X : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K}
  {Y : ℂ ⊗[ℝ] SignatureRealLieAlgebra E R F T}

theorem signature_submatrix_theta (hc : ∀ i, (c₀) (j i) = (c₁) i)
    (h : ((φ) X).val.submatrix j j = ((ψ) Y).val) :
    ((φ) ((θ) X)).val.submatrix j j = ((ψ) ((θ₁) Y)).val := by
  rw [signaturePairedComplexificationEquiv_theta,signaturePairedComplexificationEquiv_theta,
    submatrix_theta hc,h]

theorem signature_submatrix_real (hc : ∀ i, (c₀) (j i) = (c₁) i)
    (ha : ∀ i, (a₀) (j i) = (a₁) i)
    (h : ((φ) X).val.submatrix j j = ((ψ) Y).val) :
    ((φ) (complexificationConjugation (g₀) X)).val.submatrix j j =
      ((ψ) (complexificationConjugation (l₀) Y)).val :=
  real_submatrix hc ha (signature_normalized_conjugation E I F K X)
    (signature_normalized_conjugation E R F T Y) h

end ClassicalFPP.SectionSix
