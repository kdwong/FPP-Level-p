import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveCut
import AlgebraicFPP.PlanePositiveExtension
import AlgebraicFPP.PlanePositiveSubgroup
import AlgebraicFPP.PlaneDiagonalTangent
import AlgebraicFPP.PlanePositiveDifferential
import AlgebraicFPP.PlaneAmbientRestriction
import AlgebraicFPP.PlaneEvaluationOnto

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

structure DiagonalStage (φ : (G B) →* ℤˣ) (ψ : (G A) →* ℤˣ) where
  p : (G E) →* (G A)
  R : CompactDiagonal A E ψ p
  sign : ∀ k, ψ ((j₀) k) = φ k
  pull : ∀ z k, p z = (j₀) k → ∃ c, (a₀) c = z
  u : g →ₗ⁅ℂ⁆ y
  v : m →ₗ⁅ℂ⁆ x
  tangent : ∀ D, Q.inclusion (coordinateTangentMap R.b D) = u (P.inclusion (coordinateTangentMap R.w D))
  adjoint : ∀ c : G R.C, ∀ z, atPoint ((pt R.b) c).ofConv Q.adjoint (u z) =
      u (atPoint ((pt R.w) c).ofConv P.adjoint z)
  lift : ∀ z : N.parabolicData.parabolic, ∃ t : F.parabolicData.parabolic,
    t.val = u z.val ∧ F.parabolicData.projection t = v (N.parabolicData.projection z) ∧
      F.halfDensity.differential t = N.halfDensity.differential z

namespace DiagonalStage
variable {N F} (D₀ : DiagonalStage N F φ ψ)
    (Z : Representations.{0} M) (X : Representations.{0} L)

structure Coefficient (D₀ : DiagonalStage N F φ ψ) (Z : Representations.{0} M) (X : Representations.{0} L) where
  W : Type
  [add : AddCommGroup W]
  [space : Module ℂ W]
  i : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W
  inj : Function.Injective i
  compact : ∀ c k, D₀.p ((a₀) c) = (j₀) k → D₀.R.q ((a₀) c) = 1 →
    ∀ v, i (atPoint c.ofConv X.coaction v) = (atPoint k.ofConv Z.coaction).rTensor W (i v)
  lie : ∀ z v, i (X.action (D₀.v z) v) = (Z.action z).rTensor W (i v)

attribute [instance] Coefficient.add Coefficient.space

theorem test_map (A₀ : D₀.Coefficient Z X) (d : (G A) → G E)
    (hd : ∀ h, ψ h = 1 → D₀.p (d h) = h ∧ D₀.R.q (d h) = 1)
    (k : G B) (hk : φ k = 1) :
    ∃ c, (a₀) c = d ((j₀) k) ∧
      ∀ v, A₀.i (atPoint c.ofConv X.coaction v) = (atPoint k.ofConv Z.coaction).rTensor A₀.W (A₀.i v) := by
  obtain ⟨h₁,h₂⟩ := hd ((j₀) k) ((D₀.sign k).trans hk)
  obtain ⟨c,hc⟩ := D₀.pull _ k h₁
  exact ⟨c,hc,A₀.compact c k (hc ▸ h₁) (hc ▸ h₂)⟩

#print axioms test_map
end DiagonalStage
end ParityTensor
end ClassicalFPP.SectionSeven
