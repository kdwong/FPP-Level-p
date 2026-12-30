import AlgebraicFPP.SpinRayFactors
import AlgebraicFPP.RestrictLongIntertwiners
import AlgebraicFPP.SpinLineOrdinary

/-! Passage from the projected exchange identities to the normalized
operators of the minimal deformation. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {n c d ε δ : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A} {allowed : CompactType A → Prop}
  {S : Ray → Representations.{0} P.pairCoordinates}

open Langlands.LinearAlgebraicGroups
variable (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

theorem spinRayExchanges_of_angular
    (h₁ : ∀ τ, allowed τ → HasLineWeights D τ)
    (h₂ : ∀ τ, allowed τ → HasEndWeights D τ)
    (h : SpinRayExchangeFor (P := P) K x I ε δ
      (fun τ ↦ ProjectedLineFactor D τ d x I) X μ allowed S) :
    SpinRayExchanges (P := P) K x I ε δ d X μ allowed S := by
  intro J hJ hs hsub ho hm
  obtain ⟨hp,hf⟩ := h J hJ hs hsub ho hm
  refine ⟨hp,fun τ hτ ↦ ?_⟩
  obtain ⟨F⟩ := hf τ hτ
  exact ⟨F.restrictActive (projected_to_line D τ (h₁ τ hτ) (h₂ τ hτ))⟩

end ClassicalFPP.SectionSeven
