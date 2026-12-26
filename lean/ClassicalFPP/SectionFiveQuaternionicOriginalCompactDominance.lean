import ClassicalFPP.SectionFiveQuaternionicParameterDominance

/-! Dominance of the content grading for the original compact positive system. -/

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

variable {p q : ℕ} {α : Weight p} {β : Weight q}

theorem originalQuaternionicCompactContentParameter_dominant
    (hα : Antitone α) (hβ : Antitone β)
    (γ : (originalQuaternionicCompactCartan p q).root)
    (hγ : 0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re) :
    0 ≤ (γ.1 (originalQuaternionicCompactContentParameter p q α β)).re := by
  exact originalQuaternionicCompactParameter_dominant
    (quaternionicContentCoordinates α β)
    (quaternionicContentCoordinates_antitone_left hα hβ)
    (quaternionicContentCoordinates_antitone_right hα hβ)
    (fun i ↦ (quaternionicContentCoordinates_pos hα hβ i).le) γ hγ

end ClassicalFPP.SectionFive
