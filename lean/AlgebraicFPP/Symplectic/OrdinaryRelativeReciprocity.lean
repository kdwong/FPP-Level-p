import ClassicalFPP.CartanOrdinaryReciprocity

/-! The compact reciprocity criterion for a specified relative parabolic. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

theorem ordinaryParameterEvaluation_of_relative (P : CartanPair A₀ g₀)
    [P.pairCoordinates.Presentation] (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations M)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    Function.Bijective (N.parameterEvaluationCompactHom P.preservesBracket χ Z c) := by
  subst R
  exact P.ordinaryParameterEvaluation_bijective M N hA hspan hinter χ Z c

end ClassicalFPP.CartanPair
