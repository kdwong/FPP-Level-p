import ClassicalFPP.SectionFiveQuaternionicContentSectionFourInverse

/-! Descent of the Section 4 evaluation to the actual content centralizer. -/

noncomputable section

set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ} (α : Weight p) (β : Weight q)
  (hα : Antitone α) (hβ : Antitone β)

local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q)
  (quaternionicContentSignedLevelsFin α β)
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicContentSectionFourProductEval
  quaternionicCompactProductMatrix quaternionicContentMatrix

/-- The Section 4 evaluation annihilates the actual content-centralizer ideal. -/
theorem quaternionicContentCentralizerIdeal_le_sectionFourProductEval_ker :
    (quaternionicContentCentralizerHopfIdeal α β).toIdeal ≤
      RingHom.ker (quaternionicContentSectionFourProductEval α β hα hβ).toRingHom := by
  rw [quaternionicContentCentralizerHopfIdeal_toIdeal]
  apply (matrixCentralizerIdeal_le_ker_iff
    (quaternionicCompactProductMatrix p q) (quaternionicContentMatrix α β)
    (quaternionicContentSectionFourProductEval α β hα hβ)).2
  exact quaternionicContentSectionFourProductEval_commutes_content α β hα hβ

end ClassicalFPP.SectionFive
