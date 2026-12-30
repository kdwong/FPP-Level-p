import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.OrdinaryCompactEvaluation

/-! Evaluation detects the compact intertwiners into normalized induction
for the original symplectic split flag parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation] {n : ℕ}

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (N : OrdinaryInduction.NormalizedData (originalSymplecticCartanPair n).pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)

/-- Evaluation at the identity determines a rational compact intertwiner
into the normalized induction for the split flag parabolic. -/
theorem lemma47_original_parameterEvaluation_injective
    (d : Fin n → ℝ) (hpar : N.parabolicData.parabolic = lemma47OriginalSplitParabolicLie n d)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (dV : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) V) :
    Function.Injective (N.parameterEvaluationCompactHom
      (originalSymplecticCartanPair n).preservesBracket χ Z (V := V) dV) := by
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔
      (originalSymplecticCartanPair n).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    rw [hpar]
    exact lemma47_original_parabolic_compact_tangent_span n d
  exact N.parameterEvaluationCompactHom_injective
    (originalSymplecticCartanPair n).preservesBracket χ Z hspan (V := V) dV

end ClassicalFPP.SectionFour
