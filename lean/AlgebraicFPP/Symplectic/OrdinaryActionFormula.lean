import AlgebraicFPP.Symplectic.OrdinaryMovingFibre

/-! The change of the ordinary action on a specified compact module. -/

noncomputable section
open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type u} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{u} M)
  {U : Type u} [AddCommGroup U] [Module ℂ U]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

variable (ν d : Module.Dual ℂ a) (v : ℂ)
local notation "S" => (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z
local notation "Sv" => (N.parameterFunctor (D.character (ν + v • d)) P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket (D.character ν) Z
local notation "evv" => N.parameterEvaluation P.preservesBracket (D.character (ν + v • d)) Z


/-- The two evaluated Lie actions on a common compact type differ by
multiplication by the parameter change. -/
def MovingFibreFormula (ζ : Module.Dual ℂ g) (c : TauCeti.Comodule ℂ (A) U) : Prop :=
  letI := c
  ∀ (f : letI := (S).coaction; Hom ℂ (A) U (S).V)
    (fv : letI := (Sv).coaction; Hom ℂ (A) U (Sv).V)
    (he : ∀ u : U, (ev) (f u) = (evv) (fv u)) (X : g) (u : U),
    (evv) ((Sv).action X (fv u)) - (ev) ((S).action X (f u)) =
      (v * ζ X) • (ev) (f u)

theorem movingFibreFormula_of_extension
    (ζ : Module.Dual ℂ g)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hp : ∀ Y : N.parabolicData.parabolic, d (D.projection Y) = ζ Y.val)
    (hk : ∀ Y : P.k, ζ Y.val = 0)
    (c : TauCeti.Comodule ℂ (A) U) :
    P.MovingFibreFormula N D Z ν d v ζ c :=
  letI := c
  P.ordinary_moving_fibre N D Z ν d v ζ hspan hp hk (U := U)

end ClassicalFPP.CartanPair
