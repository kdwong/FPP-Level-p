import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalStage

/-! The simultaneous positive subgroup for one normalized induction in stages. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra
variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    (N : NormalizedData P M) (F : NormalizedData Q L)

local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "j₀" => pointPullback N.parabolicData.compact.coordinate
local notation "a₀" => pointPullback F.parabolicData.compact.coordinate
variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ} {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}


namespace DiagonalStage
variable {N F} (D₀ : DiagonalStage N F φ ψ)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (Z : Representations.{0} M) (X : Representations.{0} L)
    (hN : N.MeetsCompact) (hF : F.MeetsCompact)
    (U₀ : D₀.Coefficient Z X)

local notation "I" B:arg => MonoidHom.id (G B)
local notation "S" => (N.parameterFunctor (zeroTwist N) hb).obj Z
local notation "Y" => (F.parameterFunctor (zeroTwist F) hc).obj X
local notation "ev" => N.parameterEvaluation hb (zeroTwist N) Z
local notation "ev₀" => F.parameterEvaluation hc (zeroTwist F) X
local notation "ρ₁" => pointRepresentation Z.coaction
local notation "σ₁" => pointRepresentation (S).coaction
local notation "τ₁" => pointRepresentation (Y).coaction
local notation "W₁" => U₀.W


theorem diagonal_evaluation (z : N.parabolicData.parabolic)
    (f : (Y).V →ₗ[ℂ] (S).V ⊗[ℂ] (W₁))
    (he : ∀ y, (ev).rTensor (W₁) (f y) = U₀.i ((ev₀) y)) (y : (Y).V) :
    (ev).rTensor (W₁) (f ((Y).action (D₀.u z.val) y)) =
      (ev).rTensor (W₁) (((S).action z.val).rTensor (W₁) (f y)) := by
  obtain ⟨u,hu,hp,hh⟩ := D₀.lift z
  let b := Z.action (N.parabolicData.projection z)
  let a := N.halfDensity.differential z + (zeroTwist N).differential z
  have h : ((ev).rTensor (W₁)).comp (((S).action z.val).rTensor (W₁)) =
      (b.rTensor (W₁) + a • LinearMap.id).comp ((ev).rTensor (W₁)) := by
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.rTensor_tmul,N.parameterEvaluation_action,TensorProduct.add_tmul,TensorProduct.smul_tmul']
    rfl
  have h' := LinearMap.congr_fun h (f y)
  simp only [LinearMap.comp_apply] at h'
  rw [← hu,he,F.parameterEvaluation_action,hp,hh,map_add,map_smul,U₀.lie,
    h',he]
  rfl

#print axioms diagonal_evaluation
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
