import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFourOriginalCartanPair

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The bottom-layer theorem for the original symplectic pair in every rank. -/
theorem symplecticTheorem23 (n : ℕ) : Theorem23Statement (originalSymplecticCartanPair n) :=
  theorem23 _

end ClassicalFPP.SectionFour
