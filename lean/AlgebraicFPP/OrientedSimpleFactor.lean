import ClassicalFPP.InvariantEnvelopingProjection
import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedSimpleLeft
import ClassicalFPP.SectionSixRetainedFactor
import AlgebraicFPP.HCObject

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open ClassicalFPP.SectionFive

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {η : Dual ℂ D.h} {h23 : ABPTV.Theorem23Statement P}
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P' : CartanPair A g} [P'.pairCoordinates.Presentation] {D' : CompactWeightData P'}
  {r : D.h →ₗ[ℂ] D'.h} {η' : Dual ℂ D'.h} {hP : P'.AdjointDefinedOverReal}
  {J : Representations.{0} P'.pairCoordinates} {U : CompactType A}


private abbrev retainedCartan {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
    {C : BottomLayerCartan D Q} (_ : ABPTV.BottomLayerInput C X) := C

private theorem retainedTangentFinite {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
    {C : BottomLayerCartan D Q} (_ : ABPTV.BottomLayerInput C X) :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
  Q.compactLeviTangent_finiteDimensional

/-- The retained module of a simple Harish-Chandra module is
irreducible, also when the retained interval is proper. -/
theorem RetainedFactor.irreducible (F : RetainedFactor D X μ η h23 D' r η' hP J)
    (hs : CategoryTheory.Simple X) : J.IsIrreducible := by
  cases F with
  | whole C hP J E he =>
    let e := Representations.isoOfLinearEquiv (X := J) (Y := (ABPTV.inCoordinates ρP X)) E he
    letI : CategoryTheory.Simple X.obj := (HC.simple_iff X).mp hs
    have hj : CategoryTheory.Simple J := CategoryTheory.Simple.of_iso e
    exact J.simple_iff.mpr ((GK.simple_iff J).mp hj)
  | product I hμ hη L real irr σ S =>
    letI := retainedTangentFinite I
    exact L.first_irreducible_of_connected (retainedCartan I).leviPoints (retainedCartan I).leviConnected
      (I.selectedLevi h23).irreducible irr.1

end ClassicalFPP.SectionSix
