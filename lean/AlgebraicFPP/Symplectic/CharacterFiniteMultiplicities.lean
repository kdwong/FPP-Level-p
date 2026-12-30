import AlgebraicFPP.Symplectic.OrdinaryEvaluationAll
import AlgebraicFPP.Symplectic.StandardMultiplicity
import ClassicalFPP.OrdinaryCompactMultiplicityFinite
import ClassicalFPP.RationalComoduleHomModule

/-! Finite multiplicities of finite compact types for every character and every finite coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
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

def FiniteCompactMultiplicities : Prop :=
  ∀ (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{u} M) [Module.Finite ℂ Z.V]
    {V : Type u} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V),
    let S := P.ordinaryMember M N χ Z
    Module.Finite ℂ (homModule (A := ℂ ⊗[ℝ] A₀) (V := V) (W := S.V) c S.coaction)

theorem finite_compact_multiplicities_of_relative
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range) :
    P.FiniteCompactMultiplicities M N := by
  have hb := P.allParameterEvaluations_of_relative M N R he hA hspan hinter
  intro χ Z _ V _ _ _ c
  exact N.parameterEvaluation_compactHom_finite P.preservesBracket χ Z c (hb χ Z c).1

end ClassicalFPP.CartanPair
