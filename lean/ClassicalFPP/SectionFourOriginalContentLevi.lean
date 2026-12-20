import ClassicalFPP.SectionFourOriginalContentPartition
import ClassicalFPP.SectionFourOriginalContentGrading
import ClassicalFPP.SectionFourSymplecticFullLevi

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped Classical

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def formGroupCongr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D D' H H' : Matrix ι ι ℝ} (hD : D = D') (hH : H = H') :
    orthogonalMatrixCentralizerGroup D H ≃* orthogonalMatrixCentralizerGroup D' H' where
  toFun g := ⟨g.val, by rw [← hD, ← hH]; exact g.property⟩
  invFun g := ⟨g.val, by rw [hD, hH]; exact g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def formLieCongr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D D' H H' : Matrix ι ι ℝ} (hD : D = D') (hH : H = H') :
    orthogonalMatrixCentralizer D H ≃ₗ⁅ℝ⁆ orthogonalMatrixCentralizer D' H' where
  toFun X := ⟨X.val, by rw [← hD, ← hH]; exact X.property⟩
  invFun X := ⟨X.val, by rw [hD, hH]; exact X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

variable {n : ℕ} (μ : Fin n → ℤ)

abbrev OriginalContentPartition :=
  OriginalZeroContentAxes μ ⊕ (Σ a : OriginalContentLevels μ, OriginalContentLevelAxes μ a)

def originalContentSymplecticReindex :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ≃ₐ[ℝ]
      Matrix (OriginalContentPartition μ ⊕ OriginalContentPartition μ)
        (OriginalContentPartition μ ⊕ OriginalContentPartition μ) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ
    (Equiv.sumCongr (originalContentAxisEquiv μ).symm (originalContentAxisEquiv μ).symm)

theorem originalContentSymplecticReindex_J :
    originalContentSymplecticReindex μ (Matrix.J (Fin n) ℝ) =
      Matrix.J (OriginalContentPartition μ) ℝ := by
  ext (i | i) (j | j) <;>
    simp [originalContentSymplecticReindex, Matrix.reindex_apply, Matrix.reindex,
      Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

theorem originalContentSymplecticReindex_rotation :
    originalContentSymplecticReindex μ (weightedRotation (signedContent μ)) =
      fullSymplecticLeviRotation (Z := OriginalZeroContentAxes μ)
        (originalContentLevelSign μ) (fun a : OriginalContentLevels μ ↦ a.val) := by
  ext (i | i) (j | j) <;>
    simp [originalContentSymplecticReindex, Matrix.reindex_apply, Matrix.reindex,
      fullSymplecticLeviRotation, symplecticZeroExtendedRotation, weightedRotation,
      Matrix.fromBlocks, Matrix.diagonal_apply, originalContentAxisEquiv_content]

private def originalContentGroupReindex :
    symplecticMatrixCentralizerGroup (weightedRotation (signedContent μ)) ≃*
      symplecticMatrixCentralizerGroup
        (fullSymplecticLeviRotation (Z := OriginalZeroContentAxes μ)
          (originalContentLevelSign μ) (fun a : OriginalContentLevels μ ↦ a.val)) :=
  (((symplecticCentralizerUnitsEquiv _).trans
    (formCentralizerReindexEquiv
      (Equiv.sumCongr (originalContentAxisEquiv μ).symm (originalContentAxisEquiv μ).symm)
      (Matrix.J (Fin n) ℝ) (weightedRotation (signedContent μ)))).trans
    (formGroupCongr (originalContentSymplecticReindex_J μ)
      (originalContentSymplecticReindex_rotation μ))).trans
    (symplecticCentralizerUnitsEquiv _).symm

private theorem originalContentGroupReindex_matrix
    (g : symplecticMatrixCentralizerGroup (weightedRotation (signedContent μ))) :
    (originalContentGroupReindex μ g).val.val =
      originalContentSymplecticReindex μ g.val.val := by
  exact congrArg (fun v : orthogonalMatrixCentralizerGroup
    (Matrix.J (OriginalContentPartition μ) ℝ)
    (fullSymplecticLeviRotation (Z := OriginalZeroContentAxes μ)
      (originalContentLevelSign μ) (fun a : OriginalContentLevels μ ↦ a.val)) ↦ (v.val : Matrix
    (OriginalContentPartition μ ⊕ OriginalContentPartition μ)
    (OriginalContentPartition μ ⊕ OriginalContentPartition μ) ℝ))
    ((symplecticCentralizerUnitsEquiv
      (fullSymplecticLeviRotation (Z := OriginalZeroContentAxes μ)
        (originalContentLevelSign μ) (fun a : OriginalContentLevels μ ↦ a.val))).apply_symm_apply _)

private def originalContentLieReindex :
    originalSymplecticLieCentralizer (weightedRotation (signedContent μ)) ≃ₗ⁅ℝ⁆
      originalSymplecticLieCentralizer
        (fullSymplecticLeviRotation (Z := OriginalZeroContentAxes μ)
          (originalContentLevelSign μ) (fun a : OriginalContentLevels μ ↦ a.val)) :=
  (((symplecticLieCentralizerFormEquiv _).trans
    (formLieCentralizerReindexEquiv
      (Equiv.sumCongr (originalContentAxisEquiv μ).symm (originalContentAxisEquiv μ).symm)
      (Matrix.J (Fin n) ℝ) (weightedRotation (signedContent μ)))).trans
    (formLieCongr (originalContentSymplecticReindex_J μ)
      (originalContentSymplecticReindex_rotation μ))).trans
    (symplecticLieCentralizerFormEquiv _).symm

private theorem originalContentLieReindex_matrix
    (X : originalSymplecticLieCentralizer (weightedRotation (signedContent μ))) :
    (originalContentLieReindex μ X).val.val =
      originalContentSymplecticReindex μ X.val.val := rfl

/-- The complete Levi attached to the actual signed contents, retaining
the original axes, the zero symplectic factor, and every positive level. -/
def originalContentLeviGroupEquiv :
    (Matrix.symplecticGroup (OriginalZeroContentAxes μ) ℝ ×
      ∀ a : OriginalContentLevels μ,
        unitarySignatureGroup (Matrix.diagonal (originalContentLevelSign μ a))) ≃*
      symplecticMatrixCentralizerGroup (weightedRotation (signedContent μ)) :=
  (fullSymplecticLeviGroupEquiv (originalContentLevelSign μ)
    (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
    Subtype.val_injective (originalContentLevel_positive μ)).trans
      (originalContentGroupReindex μ).symm

def originalContentLeviLieEquiv :
    (LieAlgebra.Symplectic.sp (OriginalZeroContentAxes μ) ℝ ×
      ∀ a : OriginalContentLevels μ,
        unitarySignatureLie (Matrix.diagonal (originalContentLevelSign μ a))) ≃ₗ⁅ℝ⁆
      originalSymplecticLieCentralizer (weightedRotation (signedContent μ)) :=
  (fullSymplecticLeviLieEquiv (originalContentLevelSign μ)
    (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
    Subtype.val_injective (originalContentLevel_positive μ)).trans
      (originalContentLieReindex μ).symm

theorem originalContentLeviGroupEquiv_matrix
    (g : Matrix.symplecticGroup (OriginalZeroContentAxes μ) ℝ ×
      ∀ a : OriginalContentLevels μ,
        unitarySignatureGroup (Matrix.diagonal (originalContentLevelSign μ a))) :
    originalContentSymplecticReindex μ (originalContentLeviGroupEquiv μ g).val.val =
      (fullSymplecticLeviGroupEquiv (originalContentLevelSign μ)
        (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
        Subtype.val_injective (originalContentLevel_positive μ) g).val.val := by
  have hm := originalContentGroupReindex_matrix μ (originalContentLeviGroupEquiv μ g)
  have he := (originalContentGroupReindex μ).apply_symm_apply
    (fullSymplecticLeviGroupEquiv (originalContentLevelSign μ)
      (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
      Subtype.val_injective (originalContentLevel_positive μ) g)
  exact hm.symm.trans (congrArg (fun v ↦ v.val.val) he)

theorem originalContentLeviLieEquiv_matrix
    (X : LieAlgebra.Symplectic.sp (OriginalZeroContentAxes μ) ℝ ×
      ∀ a : OriginalContentLevels μ,
        unitarySignatureLie (Matrix.diagonal (originalContentLevelSign μ a))) :
    originalContentSymplecticReindex μ (originalContentLeviLieEquiv μ X).val.val =
      (fullSymplecticLeviLieEquiv (originalContentLevelSign μ)
        (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
        Subtype.val_injective (originalContentLevel_positive μ) X).val.val := by
  have hm := originalContentLieReindex_matrix μ (originalContentLeviLieEquiv μ X)
  have he := (originalContentLieReindex μ).apply_symm_apply
    (fullSymplecticLeviLieEquiv (originalContentLevelSign μ)
      (originalContentLevelSign_square μ) (fun a : OriginalContentLevels μ ↦ a.val)
      Subtype.val_injective (originalContentLevel_positive μ) X)
  exact hm.symm.trans (congrArg (fun v ↦ v.val.val) he)

theorem originalContentLevelSign_positive (a : OriginalContentLevels μ)
    (i : OriginalPositiveContentAxes μ a) :
    originalContentLevelSign μ a (originalContentRowEquiv μ a (.inl i)) = 1 := by
  change (if 0 < signedContent μ i.val then (1 : ℝ) else -1) = 1
  exact if_pos (i.property.symm ▸ originalContentLevel_positive μ a)

theorem originalContentLevelSign_negative (a : OriginalContentLevels μ)
    (i : OriginalNegativeContentAxes μ a) :
    originalContentLevelSign μ a (originalContentRowEquiv μ a (.inr i)) = -1 := by
  change (if 0 < signedContent μ i.val then (1 : ℝ) else -1) = -1
  have hn : ¬0 < signedContent μ i.val := by
    have hp := originalContentLevel_positive μ a
    rw [i.property]
    linarith
  exact if_neg hn

theorem originalContentLevel_signature_dimension (a : OriginalContentLevels μ) :
    Fintype.card (OriginalContentLevelAxes μ a) =
      Fintype.card (OriginalPositiveContentAxes μ a) +
        Fintype.card (OriginalNegativeContentAxes μ a) := by
  rw [← Fintype.card_congr (originalContentRowEquiv μ a), Fintype.card_sum]

end ClassicalFPP.SectionFour
