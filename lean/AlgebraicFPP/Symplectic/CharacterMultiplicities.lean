import AlgebraicFPP.Symplectic.AllCompactMultiplicities

/-! Simultaneous Frobenius reciprocity for varying inducing data. -/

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

/-- The same compact reciprocity identity applies to all characters
trivial on the compact subgroup and to every inducing coefficient. -/
def CharacterMultiplicities : Prop :=
  ∀ (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M),
    (χ.value : B) = 1 → P.AllCompactMultiplicities M N χ Z

theorem character_multiplicities_of_relative
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range) :
    P.CharacterMultiplicities M N := by
  have hb := P.allParameterEvaluations_of_relative M N R he hA hspan hinter
  exact fun χ Z h ↦ P.all_compact_multiplicities M N χ Z hb h

end ClassicalFPP.CartanPair
