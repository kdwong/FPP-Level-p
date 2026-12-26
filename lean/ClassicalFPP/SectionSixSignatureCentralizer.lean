import ClassicalFPP.SectionSixSignatureLevels
import ClassicalFPP.SectionSixCentralizerReindex

/-! Unitary factors of the actual two-row signature rotation centralizer. -/

noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def signatureCentralizerLieEquiv (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (skewAdjointMatricesLieSubalgebra
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K)) ×
      ∀ v : RotationPositiveLevel (Sum.elim a b),
        unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) ≃ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
        (signatureRotationMatrix E I F K a b) := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F K a b ha hb
  have r := orthogonalCentralizerReindexEquiv e.symm
    (realOrthogonalSignatureMatrix E I F K) (signatureRotationMatrix E I F K a b)
  have hd : Matrix.reindexAlgEquiv ℝ ℝ e.symm (realOrthogonalSignatureMatrix E I F K) =
      fullRotationForm
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
        (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K)) := by
    change (realOrthogonalSignatureMatrix E I F K).submatrix e e = _
    exact signature_form_level_coordinates E I F K a b ha hb
  have ht : Matrix.reindexAlgEquiv ℝ ℝ e.symm (signatureRotationMatrix E I F K a b) =
      fullRotationOperator (Z := RotationZeroSpaceIndex (E ⊕ F) (Sum.elim a b))
        (I := RotationLevelIndex (Sum.elim a b))
        (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) := by
    change (signatureRotationMatrix E I F K a b).submatrix e e = _
    exact signature_rotation_level_coordinates E I F K a b ha hb
  rw [hd, ht] at r
  exact (orthogonalAllBlocksLieEquiv _ _ (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val)
    Subtype.val_injective (rotationPositiveLevel_pos (Sum.elim a b))).trans r.symm

def signatureCentralizerGroupEquiv (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (starFormPreservingUnits
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K)) ×
      ∀ v : RotationPositiveLevel (Sum.elim a b),
        unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) ≃*
      orthogonalMatrixCentralizerGroup (realOrthogonalSignatureMatrix E I F K)
        (signatureRotationMatrix E I F K a b) := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F K a b ha hb
  have r := orthogonalCentralizerGroupReindexEquiv e.symm
    (realOrthogonalSignatureMatrix E I F K) (signatureRotationMatrix E I F K a b)
  have hd : Matrix.reindexAlgEquiv ℝ ℝ e.symm (realOrthogonalSignatureMatrix E I F K) =
      fullRotationForm
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
        (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K)) := by
    change (realOrthogonalSignatureMatrix E I F K).submatrix e e = _
    exact signature_form_level_coordinates E I F K a b ha hb
  have ht : Matrix.reindexAlgEquiv ℝ ℝ e.symm (signatureRotationMatrix E I F K a b) =
      fullRotationOperator (Z := RotationZeroSpaceIndex (E ⊕ F) (Sum.elim a b))
        (I := RotationLevelIndex (Sum.elim a b))
        (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) := by
    change (signatureRotationMatrix E I F K a b).submatrix e e = _
    exact signature_rotation_level_coordinates E I F K a b ha hb
  rw [hd, ht] at r
  exact (orthogonalAllBlocksGroupEquiv _ _ (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val)
    Subtype.val_injective (rotationPositiveLevel_pos (Sum.elim a b))).trans r.symm

end ClassicalFPP.SectionSix
