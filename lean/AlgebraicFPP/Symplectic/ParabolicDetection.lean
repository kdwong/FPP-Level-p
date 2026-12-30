import AlgebraicFPP.Symplectic.DetectionStatement

/-! Specialization of compact reciprocity to a parabolic before the choice
of inducing coefficient and continuous character. -/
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

open TauCeti.Comodule

def DetectsOnParabolic (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) : Prop :=
  ∀ (I J : Type u) (χ : I → J → PairCharacter N.parabolicData.parabolicPair)
    (_ : ∀ i j, ((χ i j).value : B) = 1) (Z : I → Representations.{u} M),
    P.DetectsFamily M N χ Z r

theorem detection_on_parabolic (hb : P.AllParameterEvaluations M N)
    {r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B} (hr : N.parabolicData.compact.coordinate = r) :
    P.DetectsOnParabolic M N r :=
  fun _ _ χ hχ Z ↦ P.detectsFamily_of_reciprocity M N χ Z r hr hb hχ

end ClassicalFPP.CartanPair
