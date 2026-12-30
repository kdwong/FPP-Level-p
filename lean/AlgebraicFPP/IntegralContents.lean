import ClassicalFPP.SectionSixContentBoundaries

/-! Coordinates and integral contents on the full orthogonal Cartan. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionSix

abbrev FullIndex (a b ε δ : ℕ) := (Fin a ⊕ Fin b) ⊕ Fin ε × Fin δ

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

def integralContents (α : Weight a) (β : Weight b) (ε δ : ℕ) : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0)) (fun _ ↦ 0)

end ClassicalFPP.SectionSix
