import ClassicalFPP.SectionFiveQuaternionicFullCartan
import ClassicalFPP.SectionFiveQuaternionicGradedLevi
import ClassicalFPP.RootGradedLeviRootSpaces

/-! The full quaternionic Cartan lies in the zero-grade Levi. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)

theorem quaternionicFullCartan_le_gradedLevi (a : I → ℝ) :
    quaternionicFullCartan ε hε ≤ quaternionicGradedLevi ε hε a := by
  intro X hX
  exact cartan_le_zeroRealRootSubalgebra h (symplecticDiagonalParameter a) hX

end ClassicalFPP.SectionFive
