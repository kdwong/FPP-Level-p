import AlgebraicFPP.IntegralContents
import ClassicalFPP.SectionSevenContents

/-! The half-integral contents on the full orthogonal Cartan. -/

noncomputable section
open ClassicalFPP.SectionSix
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

def contents {a b : ℕ} (α : Weight a) (β : Weight b) (ε δ : ℕ) : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim (spinContent α β ε δ) (spinContent β α δ ε)) (fun _ ↦ 0)

end ClassicalFPP.SectionSeven
