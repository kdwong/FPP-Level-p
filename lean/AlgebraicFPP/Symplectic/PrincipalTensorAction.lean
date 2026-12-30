import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.EvaluationOnCopy
import AlgebraicFPP.Symplectic.OrdinaryMovingFibre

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

/-- Evaluate the infinitesimal action on a compact copy and apply a
fixed linear functional on the inducing representation. -/
def principalTensorAction
    (f : letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U := c; letI := (F ν).coaction; Hom ℂ (ℂ ⊗[ℝ] A₀) U (F ν).V) :
    Module.Dual ℂ (L ⊗[ℂ] U) :=
  evaluationOnCopy c j (F ν) (l₀.comp (e ν)) f

theorem principalTensorAction_pure
    (f : letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U := c; letI := (F ν).coaction; Hom ℂ (ℂ ⊗[ℝ] A₀) U (F ν).V)
    (B : L) (u : U) :
    letI := c
    letI := (F ν).coaction
    principalTensorAction P N D Z c j l₀ ν f (B ⊗ₜ[ℂ] u) =
      l₀ ((e ν) ((F ν).action (j B) (f u))) :=
  evaluationOnCopy_tmul c j (F ν) (l₀.comp (e ν)) f B u

theorem principalTensorAction_change
    (ν' : Module.Dual ℂ a)
    (f : letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U := c; letI := (F ν).coaction; Hom ℂ (ℂ ⊗[ℝ] A₀) U (F ν).V)
    (f' : letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U := c; letI := (F ν').coaction; Hom ℂ (ℂ ⊗[ℝ] A₀) U (F ν').V)
    (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g₀)) (t : Module.Dual ℂ L) (q : Module.Dual ℂ V)
    (I : U →ₗ[ℂ] V) (x y : ℂ)
    (he : letI := c; letI := (F ν).coaction; ∀ u, l₀ ((e ν) (f u)) = q (I u))
    (hζ : ∀ B, ζ (j B) = y * t B)
    (h : letI := c; letI := (F ν).coaction; letI := (F ν').coaction; ∀ X u, (e ν') ((F ν').action X (f' u)) - (e ν) ((F ν).action X (f u)) =
      (x * ζ X) • (e ν) (f u)) :
    principalTensorAction P N D Z c j l₀ ν' f' - principalTensorAction P N D Z c j l₀ ν f =
      (x * y) • (TensorProduct.dualDistrib ℂ L V (t ⊗ₜ[ℂ] q)).comp
        (TensorProduct.map LinearMap.id I) := by
  letI := c
  letI := (F ν).coaction
  letI := (F ν').coaction
  refine evaluationOnCopy_sub c j (F ν) (l₀.comp (e ν)) f (F ν') (l₀.comp (e ν')) f'
    ζ t q I x y he hζ ?_
  intro X u
  have hh := congrArg l₀ (h X u)
  rw [map_sub,map_smul] at hh
  exact hh

end ClassicalFPP.CartanPair
