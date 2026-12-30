import AlgebraicFPP.InductionCoverSubquotient
import AlgebraicFPP.InductionStageTwist

/-! Transfer of a relative constituent between quotients of a common covering. -/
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
/-- Transfer a subquotient of induction between two quotients of a common
cover. The two identifications take place before induction on the parabolic
and on the desired constituent itself. -/
theorem transfer_subquotient (n : ℕ) (χ : PairCharacter Q)
    (U : Representations.{0} I.parabolicPair) (V : Representations.{0} O.parabolicPair)
    (Z : Representations.{0} P) (X : Representations.{0} T)
    (hZ : Representations.IsSubquotient Z (I.induced n U))
    (e : pairCharacterTwist (J.parabolicCharacter χ) (b.H.pull U) ≅ c.H.pull V)
    (a : pairCharacterTwist χ (b.F.pull Z) ≅ c.F.pull X) :
    Representations.IsSubquotient X (O.induced n V) := by
  obtain ⟨d⟩ := J.twist_induced χ n (b.H.pull U) (c.H.pull V) e
  have h := b.lift_subquotient hc hc' n U Z hZ
  exact c.descend_subquotient hc hc' n V X ((h.twist χ).of_isos a d)

end StageCover

end ClassicalFPP
