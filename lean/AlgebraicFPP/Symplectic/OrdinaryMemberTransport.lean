import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.OrdinaryInductionCoefficientTwist

/-! Evaluation and the coefficient twist for an identified member of an ordinary family. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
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


abbrev ordinaryWithCoefficient (W : Representations.{u} M) :
    Representations.{u} P.pairCoordinates :=
  (N.functor P.preservesBracket).obj W

def ordinaryMemberIso (χ : PairCharacter M)
    (ψ : PairCharacter N.parabolicData.parabolicPair)
    (e : ψ = χ.pullbackAlong N.parabolicData.projection
      N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint)
    (Z W : Representations.{u} M) (S : Representations.{u} P.pairCoordinates)
    (hs : S = P.ordinaryMember M N ψ Z) (hw : W = pairCharacterTwist χ Z) :
    S ≅ P.ordinaryWithCoefficient M N W := by
  subst S W ψ
  exact N.parameterInductionTwistIso P.preservesBracket χ Z

def ordinaryMemberEvaluation (ψ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{u} M) (S : Representations.{u} P.pairCoordinates)
    (hs : S = P.ordinaryMember M N ψ Z)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (j : Z.V ≃ₗ[ℂ] V) :
    S.V →ₗ[ℂ] V := by
  subst S
  exact j.toLinearMap.comp (N.parameterEvaluation P.preservesBracket ψ Z)

end ClassicalFPP.CartanPair
