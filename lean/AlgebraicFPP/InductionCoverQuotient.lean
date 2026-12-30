import AlgebraicFPP.InductionCoverProjected
import AlgebraicFPP.CoverProjectedQuotient
import AlgebraicFPP.RelativeLifts

/-! Induction through a quotient of the coefficient on a common covering. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
namespace StageCover
variable {l₀ : Type} [LieRing l₀] [LieAlgebra ℂ l₀]
  {P₀ : GKCoordinates A' l₀} [P₀.Presentation] {N : RelativeNormalizedInductionData P P₀}
  {J : InductionStage Q B'} (b : StageCover N.stage J)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B')]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (hc' : ∀ z : B', z*z = z → z = 0 ∨ z = 1)
  {C C' l : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing C'] [HopfAlgebra ℂ C']
  [LieRing l] [LieAlgebra ℂ l] {T : GKCoordinates C l} [T.Presentation]
  {O : InductionStage T C'} (c : StageCover O J)

include hc hc' in
/-- A quotient on the common cover suffices, since the descending
part maps onto the prescribed coefficient. The kernel condition is
tested on the common parabolic before projecting. -/
theorem transfer_quotient (χ : PairCharacter Q)
    (U : Representations.{0} P₀) (V : Representations.{0} O.parabolicPair)
    (Z : Representations.{0} P) (X : Representations.{0} T)
    (hs : N.LiftsFromQuotients Z U) (Y : Representations.{0} J.parabolicPair)
    (hk : ∀ x, N.projection (b.H.lie x) = 0 → ∀ v,
      Y.action x v = LinearMap.trace ℂ N.radical.V (N.radical.action (b.H.lie x)) • v)
    (q : Y ⟶ b.H.pull (N.normalizedInflationFunctor.obj U))
    (hq : Function.Surjective (linearMap q))
    (e : pairCharacterTwist (J.parabolicCharacter χ) Y ≅ c.H.pull V)
    (a : pairCharacterTwist χ (b.F.pull Z) ≅ c.F.pull X) :
    Representations.IsSubquotient X (O.induced N.degree V) := by
  have h : N.NormalizedKernel ((b.H.projection hc').obj Y) := by
    intro x hx
    obtain ⟨w,rfl⟩ := b.H.lie.surjective x
    exact b.H.project_scalar hc' Y w _ (hk w hx)
  obtain ⟨p,hp⟩ := b.H.project_quotient hc' Y (N.normalizedInflationFunctor.obj U) q hq
  exact b.transfer_projected hc hc' c N.degree χ Y V Z X (hs _ h p hp) e a

end StageCover

end ClassicalFPP
