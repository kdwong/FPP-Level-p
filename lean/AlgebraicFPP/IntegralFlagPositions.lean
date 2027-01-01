import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixRetainedFactor
import ClassicalFPP.SectionSevenCoveredPosition

/-! The selected compact types on a retained factor, allowing a central cover. -/
set_option Elab.async false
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


/-- For a central cover it suffices to descend the shifts of types which occur.
A type of the covering group need not descend in the absence of occurrence. -/
def RetainedPositions (D : CompactWeightData P) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) (η : Dual ℂ D.h) (h23 : ABPTV.Theorem23Statement P)
    (D' : CompactWeightData P') (r : D.h →ₗ[ℂ] D'.h) (η' : Dual ℂ D'.h)
    (hP : P'.AdjointDefinedOverReal) (J : Representations.{0} P'.pairCoordinates) : Prop :=
  D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ → D.IsHighestWeight μ η →
  ∀ {U : CompactType A}, D'.IsHighestWeight U η' →
    CompactRealization (P'.pairCoordinatesConjugation hP) →
    (SeparatingPointFamily fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k) →
    U.Occurs J.coaction ∧ ∀ (τ : CompactType A) (ν : Dual ℂ D'.h),
      D'.IsHighestWeight τ ν → τ.Occurs J.coaction →
      SectionSeven.SpinPosition D X μ η ((ν - η').comp r) h23
        (P'.pairCoordinatesConjugation hP) J U τ

theorem RetainedFactor.toPositions (F : RetainedFactor D X μ η h23 D' r η' hP J) :
    RetainedPositions D X μ η h23 D' r η' hP J := by
  intro low hw U hU pts sep
  obtain ⟨ho,h⟩ := F.positions low hw hU pts sep
  exact ⟨ho,fun τ ν ht _ ↦ .ordinary (h τ ν ht)⟩

#print axioms RetainedFactor.toPositions
end ClassicalFPP.SectionSix
