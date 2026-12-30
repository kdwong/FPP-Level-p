import AlgebraicFPP.OrthogonalBasisEntries
import ClassicalFPP.SectionSixSignatureMatrices
import ClassicalFPP.RetainedLieResults

/-! Real conjugation preserves matrices supported on a union of
compact planes or on its complement, including any unpaired axes. -/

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

local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "J" => OrthogonalCompactIndex E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K
local notation "φ" => signaturePairedComplexificationEquiv E I F K
local notation "σ" => complexificationConjugation (g₀)

theorem signature_real_entry (X : ℂ ⊗[ℝ] g₀) (i j : J) :
    ((Φ) ((σ) X)).val i j = conj (((Φ) X).val i j) := by
  induction X using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    exact (map_zero (starRingEnd ℂ)).symm
  | tmul c x =>
    rw [complexificationConjugation_tmul,signatureComplexificationEquiv_tmul_val,
      signatureComplexificationEquiv_tmul_val]
    simp [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  | add X Y hX hY =>
    rw [map_add,map_add,map_add]
    change ((Φ) ((σ) X)).val i j + ((Φ) ((σ) Y)).val i j =
      conj (((Φ) X).val i j + ((Φ) Y).val i j)
    rw [map_add,hX,hY]

theorem signature_supported_real {s : Set (J)} (hs : ∀ i, (opp) i ∈ s ↔ i ∈ s)
    (X : ℂ ⊗[ℝ] g₀) (hx : Supported s ((φ) X).val) :
    Supported s ((φ) ((σ) X)).val := by
  rw [signaturePairedComplexificationEquiv_val,← signatureComplexificationEquiv_val] at hx ⊢
  exact (orthogonalCompactBasis_paired E I F K).conjugate
    (orthogonalCompactBasisInverse_paired E I F K) hs (orthogonalCompactBasis_mul_inverse E I F K)
    (signature_real_entry E I F K X) hx

end ClassicalFPP.SectionSix
