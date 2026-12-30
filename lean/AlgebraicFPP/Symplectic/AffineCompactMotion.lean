import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.OrdinaryCompactMotion
import AlgebraicFPP.Symplectic.RealAffineInduction

/-! Compact comparison and the Lie action along an affine line of ordinary parameters. -/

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

abbrev affineParameterFamily (hm : P.CompactMotion M N)
    (c : ℝ → PairCharacter N.parabolicData.parabolicPair)
    (ht : ∀ t, P.TrivialParameterRestriction M N (c t))
    (z : Module.Dual ℂ (ℂ ⊗[ℝ] g₀))
    (hsp : N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (hz : ∀ T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀), z (P.pairCoordinates.inclusion T) = 0)
    (hc : ∀ (v : ℝ) (Y : N.parabolicData.parabolic),
      (c v).differential Y - (c 0).differential Y = (v : ℂ) * z Y.val)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (Z : Representations.{0} M) :=
  SectionFive.ordinary_real_affine N P.preservesBracket Z c z hsp hz hc hA
    (fun v ↦ hm (c 0) (c v) (ht 0) (ht v) Z)

end ClassicalFPP.CartanPair
