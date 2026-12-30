import AlgebraicFPP.InductionCoverComparison
import AlgebraicFPP.SubquotientTransport

/-! Preservation and reflection of subquotients of relative induction under coverings. -/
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

include hc hc' in
theorem lift_subquotient (n : ℕ) (U : Representations.{0} I.parabolicPair)
    (Z : Representations.{0} P) (hZ : Representations.IsSubquotient Z (I.induced n U)) :
    Representations.IsSubquotient (b.F.pull Z) (J.induced n (b.H.pull U)) := by
  obtain ⟨i,hi⟩ := b.induction_embedding hc hc' n U
  exact (hZ.map b.F.pullFunctor).of_embedding i hi

include hc hc' in
theorem descend_subquotient (n : ℕ) (U : Representations.{0} I.parabolicPair)
    (Z : Representations.{0} P)
    (hZ : Representations.IsSubquotient (b.F.pull Z) (J.induced n (b.H.pull U))) :
    Representations.IsSubquotient Z (I.induced n U) := by
  letI := b.F.fullyFaithful.full
  letI := b.F.fullyFaithful.faithful
  letI : (b.F.projection hc).IsRightAdjoint := (b.F.adjunction hc).isRightAdjoint
  letI : (b.F.projection hc).PreservesEpimorphisms :=
    ⟨fun f _ ↦ GK.epi_of_surjective _
      (b.F.projection_surjective hc S.linearReductivity f (GK.surjective f))⟩
  let e : Z ≅ (b.F.projection hc).obj (b.F.pull Z) :=
    asIso ((b.F.adjunction hc).unit.app Z)
  exact (hZ.map (b.F.projection hc)).of_isos e.symm (b.projectedInductionIso hc hc' n U)

include hc hc' in
/-- Induction on either quotient has exactly the same subquotients
among the modules inflated from that quotient. -/
theorem subquotient_iff (n : ℕ) (U : Representations.{0} I.parabolicPair)
    (Z : Representations.{0} P) :
    Representations.IsSubquotient Z (I.induced n U) ↔
      Representations.IsSubquotient (b.F.pull Z) (J.induced n (b.H.pull U)) :=
  ⟨b.lift_subquotient hc hc' n U Z, b.descend_subquotient hc hc' n U Z⟩

end StageCover

end ClassicalFPP
