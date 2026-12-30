import AlgebraicFPP.InductionStageCover
import AlgebraicFPP.CoverDerived

/-! Descent of cohomological induction through a covering of pairs. -/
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

/-- Coinduction commutes with passage to the descending submodule. -/
def coinductionIso :
    J.coinduction ⋙ b.G.projection hc' ≅ b.H.projection hc' ⋙ I.coinduction :=
  (((b.G.adjunction hc').comp J.coinductionAdjunction).ofNatIsoLeft b.lieSquare).rightAdjointUniq
    (I.coinductionAdjunction.comp (b.H.adjunction hc'))

/-- The part of the induced module descending through the ambient covering
is induction of the part descending through the parabolic covering. -/
def inductionIso (n : ℕ) (Y : Representations.{0} J.parabolicPair) :
    (b.F.projection hc).obj (J.induced n Y) ≅
      I.induced n ((b.H.projection hc').obj Y) :=
  (b.F.derived b.G I.compact J.compact hc hc' b.ambient_lie b.compact n).app
    (J.coinduction.obj Y) ≪≫ (I.derived n).mapIso ((b.coinductionIso hc').app Y)

/-- Recover the original induction for a coefficient pulled back to the
cover. No equality of the two covering kernels is assumed. -/
def projectedInductionIso (n : ℕ) (U : Representations.{0} I.parabolicPair) :
    (b.F.projection hc).obj (J.induced n (b.H.pull U)) ≅ I.induced n U := by
  letI := b.H.fullyFaithful.full
  letI := b.H.fullyFaithful.faithful
  let e : U ≅ (b.H.projection hc').obj (b.H.pull U) :=
    asIso ((b.H.adjunction hc').unit.app U)
  exact b.inductionIso hc hc' n (b.H.pull U) ≪≫
    (I.derived n).mapIso (I.coinduction.mapIso e.symm)

include hc hc' in
theorem induction_embedding (n : ℕ) (U : Representations.{0} I.parabolicPair) :
    ∃ i : b.F.pull (I.induced n U) ⟶ J.induced n (b.H.pull U),
      Function.Injective (linearMap i) := by
  let e := b.projectedInductionIso hc hc' n U
  let Y := J.induced n (b.H.pull U)
  exact ⟨b.F.pullFunctor.map e.inv ≫ (b.F.adjunction hc).counit.app Y,
    (b.F.counit_injective hc Y).comp (GK.injective (b.F.pullFunctor.map e.inv))⟩

end StageCover

end ClassicalFPP
