import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.PrincipalTensorAction
import AlgebraicFPP.Symplectic.OrdinaryActionFormula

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

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (j : L →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)) (l₀ : Module.Dual ℂ Z.V)
    (ν : Module.Dual ℂ a)
local notation "F" w:arg => (N.parameterFunctor (D.character w) P.preservesBracket).obj Z
local notation "e" w:arg => N.parameterEvaluation P.preservesBracket (D.character w) Z

/-- If the inducing space is a line, common evaluation of the compact
copies gives the variation of the action on the whole tensor product. -/
theorem principalTensorAction_on_line (d : Module.Dual ℂ a) (x y : ℂ)
    (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g₀)) (t : Module.Dual ℂ L) (q : Module.Dual ℂ V)
    (hl : Function.Injective l₀)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hp : ∀ Y : N.parabolicData.parabolic, d (D.projection Y) = ζ Y.val)
    (hk : ∀ Y : P.k, ζ Y.val = 0)
    (hζ : ∀ B, ζ (j B) = y * t B)
    (f : ∀ w : Module.Dual ℂ a, letI := c; letI := (F w).coaction
      Hom ℂ (A) U (F w).V) (I : U →ₗ[ℂ] V)
    (he : letI := c; ∀ w : Module.Dual ℂ a, letI := (F w).coaction
      ∀ u, l₀ ((e w) (f w u)) = q (I u)) :
    let ν' := ν + x • d
    principalTensorAction P N D Z c j l₀ ν' (f ν') - principalTensorAction P N D Z c j l₀ ν (f ν) =
      (x * y) • (TensorProduct.dualDistrib ℂ L V (t ⊗ₜ[ℂ] q)).comp
        (TensorProduct.map LinearMap.id I) := by
  intro ν'
  letI := c
  exact P.principalTensorAction_change N D Z c j l₀ ν ν' (f ν) (f ν') ζ t q I x y
    (he ν) hζ (P.movingFibreFormula_of_extension N D Z ν d x ζ hspan hp hk c
      (f ν) (f ν') (fun u ↦ hl ((he ν u).trans (he ν' u).symm)))

end ClassicalFPP.CartanPair
