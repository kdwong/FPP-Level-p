import AlgebraicFPP.InductionCoverSubquotient
import AlgebraicFPP.InductionStageTwist

/-! Transfer of induction from the largest submodule descending through a covering. -/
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
/-- The coefficient need not descend. The induction of its descending
part embeds in the induction of the full coefficient on the cover. -/
theorem lift_projected (n : ℕ) (Y : Representations.{0} J.parabolicPair)
    (Z : Representations.{0} P)
    (hZ : Representations.IsSubquotient Z
      (I.induced n ((b.H.projection hc').obj Y))) :
    Representations.IsSubquotient (b.F.pull Z) (J.induced n Y) := by
  let e := b.inductionIso hc hc' n Y
  let i := (b.F.adjunction hc).counit.app (J.induced n Y)
  have h := hZ.of_isos (Iso.refl Z) e.symm
  exact (h.map b.F.pullFunctor).of_embedding i (b.F.counit_injective hc _)

include hc hc' in
/-- Transfer from the projection of a coefficient. This permits the
fine principal series to have constituents with several central characters
on the common covering. -/
theorem transfer_projected (n : ℕ) (χ : PairCharacter Q)
    (Y : Representations.{0} J.parabolicPair) (V : Representations.{0} O.parabolicPair)
    (Z : Representations.{0} P) (X : Representations.{0} T)
    (hZ : Representations.IsSubquotient Z (I.induced n ((b.H.projection hc').obj Y)))
    (e : pairCharacterTwist (J.parabolicCharacter χ) Y ≅ c.H.pull V)
    (a : pairCharacterTwist χ (b.F.pull Z) ≅ c.F.pull X) :
    Representations.IsSubquotient X (O.induced n V) := by
  obtain ⟨d⟩ := J.twist_induced χ n Y (c.H.pull V) e
  have h := b.lift_projected hc hc' n Y Z hZ
  exact c.descend_subquotient hc hc' n V X ((h.twist χ).of_isos a d)

end StageCover

end ClassicalFPP
