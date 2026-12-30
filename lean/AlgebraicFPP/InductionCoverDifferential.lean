import AlgebraicFPP.InductionCoverTransfer
import AlgebraicFPP.CoverLieEquivalence

/-! Transfer of a relative constituent using differential identities. -/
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
variable {I : InductionStage P A'} {J : InductionStage Q B'} (b : StageCover I J)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B')]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (hc' : ∀ z : B', z*z = z → z = 0 ∨ z = 1)
  {C C' l : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing C'] [HopfAlgebra ℂ C']
  [LieRing l] [LieAlgebra ℂ l] {T : GKCoordinates C l} [T.Presentation]
  {O : InductionStage T C'} (c : StageCover O J)

include hc hc' in
/-- Transfer by two Lie intertwiners on the connected compact covering
groups. The same differential is used on the constituent and, by restriction,
on the normalized parabolic coefficient. -/
theorem transfer_by_differential (n : ℕ) (χ : PairCharacter Q)
    (U : Representations.{0} I.parabolicPair) (V : Representations.{0} O.parabolicPair)
    (Z : Representations.{0} P) (X : Representations.{0} T)
    (hZ : Representations.IsSubquotient Z (I.induced n U))
    (f : U.V ≃ₗ[ℂ] V.V)
    (hf : ∀ (x : J.parabolic) v, f (U.action (b.H.lie x) v) + χ.differential x.val • f v =
      V.action (c.H.lie x) (f v))
    (a : Z.V ≃ₗ[ℂ] X.V)
    (ha : ∀ x v, a (Z.action (b.F.lie x) v) + χ.differential x • a v =
      X.action (c.F.lie x) (a v)) :
    Representations.IsSubquotient X (O.induced n V) :=
  b.transfer_subquotient hc hc' c n χ U V Z X hZ
    (b.H.twistIso c.H hc' (J.parabolicCharacter χ) U V f hf)
    (b.F.twistIso c.F hc χ Z X a ha)

end StageCover

end ClassicalFPP
