import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.ParabolicEnvelopingAction

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The adjoint coaction of the wall Levi preserves its Lie bracket. -/
theorem lemma47SplitWallLevi_preservesBracket {n : ℕ} (a : Fin n → ℝ) :
    EnvelopingCoaction.PreservesBracket (lemma47SplitLeviPair a).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective
    (lemma47SplitLeviPair a).adjoint (lemma47SplitAmbientPair a).adjoint
    (lemma47SplitAmbient_preservesBracket a) (lemma47OriginalSplitLeviLie n a).incl
    Subtype.val_injective (lemma47SplitLeviPair_adjoint a)

end ClassicalFPP.SectionFour
