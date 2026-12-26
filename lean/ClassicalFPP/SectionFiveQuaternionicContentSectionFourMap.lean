import ClassicalFPP.SectionFiveQuaternionicContentCentralizerUniversal
import ClassicalFPP.SectionFourCompactLeviComplexEvaluation

/-! The Section 4 compact Levi evaluated on the actual quaternionic content centralizer. -/

noncomputable section

set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}

/-- Signed content levels, indexed as in the Section 4 compact Levi. -/
def quaternionicContentSignedLevelsFin (α : Weight p) (β : Weight q) :
    Fin (p + q) → ℝ :=
  quaternionicContentSignedLevels α β ∘ finSumFinEquiv.symm

/-- The upper block of the actual content centralizer, reindexed to `Fin (p + q)`. -/
def quaternionicContentLeviUniversalFinGL
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    Matrix.GeneralLinearGroup (Fin (p + q))
      (quaternionicContentCompactLeviCoordinateAlgebra α β) :=
  Matrix.GeneralLinearGroup.mk''
    ((quaternionicContentLeviUniversalMatrix α β).toBlocks₁₁.submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_submatrix_equiv finSumFinEquiv.symm finSumFinEquiv.symm).mpr
        (quaternionicContentLeviUniversalUpper_isUnit α β hα hβ)))

theorem quaternionicContentLeviUniversalFinGL_commutes
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    Commute (quaternionicContentLeviUniversalFinGL α β hα hβ).val
      (Matrix.diagonal (fun i : Fin (p + q) ↦
        algebraMap ℝ (quaternionicContentCompactLeviCoordinateAlgebra α β)
          (quaternionicContentSignedLevelsFin α β i))) := by
  apply (matrix_commute_real_diagonal_iff _
    (quaternionicContentSignedLevelsFin α β)).mpr
  intro i j hij
  exact quaternionicContentLeviUniversalUpper_off_signed_levels α β
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) hij

/-- Evaluation of the completed Section 4 compact Levi coordinate algebra on
the actual quaternionic content-centralizer quotient. -/
def quaternionicContentSectionFourCoordinateMap
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q)
      (quaternionicContentSignedLevelsFin α β)) →ₐ[ℂ]
        quaternionicContentCompactLeviCoordinateAlgebra α β :=
  compactLeviComplexCoordinateEval (p + q)
    (quaternionicContentSignedLevelsFin α β)
    (quaternionicContentLeviUniversalFinGL α β hα hβ)
    (quaternionicContentLeviUniversalFinGL_commutes α β hα hβ)

theorem quaternionicContentSectionFourCoordinateMap_upper
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    (compactLeviUniversalGeneralLinear (p + q)
      (quaternionicContentSignedLevelsFin α β)).val.map
        (quaternionicContentSectionFourCoordinateMap α β hα hβ) =
      (quaternionicContentLeviUniversalFinGL α β hα hβ).val :=
  compactLeviComplexCoordinateEval_upperBlock (p + q)
    (quaternionicContentSignedLevelsFin α β)
    (quaternionicContentLeviUniversalFinGL α β hα hβ)
    (quaternionicContentLeviUniversalFinGL_commutes α β hα hβ)

end ClassicalFPP.SectionFive
