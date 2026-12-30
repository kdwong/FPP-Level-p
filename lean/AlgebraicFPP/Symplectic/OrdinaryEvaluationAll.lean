import AlgebraicFPP.Symplectic.OrdinaryRelativeReciprocity

/-! Simultaneous compact reciprocity for all inducing characters. -/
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

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

abbrev AllParameterEvaluations : Prop :=
  ∀ (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations M)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V),
    Function.Bijective (N.parameterEvaluationCompactHom P.preservesBracket χ Z c)

theorem allParameterEvaluations_of_relative
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range) :
    P.AllParameterEvaluations M N := by
  intro χ Z V hV hM c
  exact P.ordinaryParameterEvaluation_of_relative M N R he hA hspan hinter χ Z c

end ClassicalFPP.CartanPair
