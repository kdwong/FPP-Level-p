import ClassicalFPP.SectionFiveQuaternionicCompactRoots
import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFiveContents

/-! The compact weight determined by the two original quaternionic rows. -/

noncomputable section

namespace ClassicalFPP.SectionFive

/-- The original compact weight associated with the two quaternionic rows. -/
def originalQuaternionicRowWeight (p q : ℕ) (α : Weight p) (β : Weight q) :
    Module.Dual ℂ (originalQuaternionicCompactCartan p q) :=
  originalQuaternionicCompactWeightEquiv p q
    (minusculeRowWeight (fun i ↦ (α i : ℂ)),
      minusculeRowWeight (fun j ↦ (β j : ℂ)))

end ClassicalFPP.SectionFive
