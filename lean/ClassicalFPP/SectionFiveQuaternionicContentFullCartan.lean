import ClassicalFPP.SectionFiveQuaternionicContentLevi
import ClassicalFPP.SectionFiveQuaternionicFullCartanLevi

/-! Cartan inclusion for the parabolic defined by the contents. -/

noncomputable section

open ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

theorem quaternionicFullCartan_le_contentLevi
    (α : Weight p) (β : Weight q) :
    quaternionicFullCartan ε hε ≤ quaternionicContentLevi α β :=
  quaternionicFullCartan_le_gradedLevi ε hε (quaternionicContentCoordinates α β)

theorem quaternionicContentGrading_mem_fullCartan
    (α : Weight p) (β : Weight q) :
    quaternionicContentGrading α β ∈ quaternionicFullCartan ε hε :=
  (quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β)).property

end ClassicalFPP.SectionFive
