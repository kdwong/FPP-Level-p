import ClassicalFPP.SectionFiveQuaternionicSplitVectors

/-! Coordinate formulas for the original quaternionic split defining action. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "H" => (quaternionicResidualSplitElement s m d).val.val

theorem quaternionicResidualSplitMatrix_upper_positive (v : Idx → ℂ) (j : Fin s) :
    (H).mulVec v (.inl (.inl (j.castAdd m))) =
      (d j : ℂ) * v (.inl (.inr j)) := by
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, Fin.castAdd_inj]

theorem quaternionicResidualSplitMatrix_upper_negative (v : Idx → ℂ) (j : Fin s) :
    (H).mulVec v (.inl (.inr j)) =
      (d j : ℂ) * v (.inl (.inl (j.castAdd m))) := by
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, Matrix.conjTranspose_apply, apply_ite]

theorem quaternionicResidualSplitMatrix_lower_positive (v : Idx → ℂ) (j : Fin s) :
    (H).mulVec v (.inr (.inl (j.castAdd m))) =
      -(d j : ℂ) * v (.inr (.inr j)) := by
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, Matrix.conjTranspose_apply, Matrix.transpose_apply, Fin.castAdd_inj, apply_ite]

theorem quaternionicResidualSplitMatrix_lower_negative (v : Idx → ℂ) (j : Fin s) :
    (H).mulVec v (.inr (.inr j)) =
      -(d j : ℂ) * v (.inr (.inl (j.castAdd m))) := by
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem quaternionicResidualSplitMatrix_upper_tail (v : Idx → ℂ) (j : Fin m) :
    (H).mulVec v (.inl (.inl (j.natAdd s))) = 0 := by
  have h (k : Fin s) : j.natAdd s ≠ k.castAdd m := by
    intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
    omega
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, h]

theorem quaternionicResidualSplitMatrix_lower_tail (v : Idx → ℂ) (j : Fin m) :
    (H).mulVec v (.inr (.inl (j.natAdd s))) = 0 := by
  have h (k : Fin s) : j.natAdd s ≠ k.castAdd m := by
    intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
    omega
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, quaternionicResidualSplitBlock,
    Matrix.fromBlocks, Matrix.conjTranspose_apply, Matrix.transpose_apply, h]

end ClassicalFPP.SectionFive
