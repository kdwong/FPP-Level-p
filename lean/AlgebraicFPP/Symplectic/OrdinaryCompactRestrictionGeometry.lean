import AlgebraicFPP.Symplectic.CharacterOccurrence
import AlgebraicFPP.Symplectic.OrdinaryCompactMotion

/-! Compact equivalence and occurrence from the geometry of the
ordinary parabolic, for every inducing character and coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

theorem compact_motion_of_relative
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range) :
    P.CompactMotion M N := by
  have hb := P.allParameterEvaluations_of_relative M N R he hA hspan hinter
  exact P.compact_motion M N hb

theorem character_occurrence_of_relative
    (R : RelativeNormalizedInductionData P.pairCoordinates M) (he : N.parabolicData = R)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : R.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : R.parabolic, x.val ∈ P.k → x ∈ R.parabolicPair.inclusion.range)
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : R.compact.coordinate = r) :
    P.CharacterOccurrence M N r := by
  have hb := P.allParameterEvaluations_of_relative M N R he hA hspan hinter
  apply P.character_occurrence M N r hb
  rw [he]
  exact hr

end ClassicalFPP.CartanPair
