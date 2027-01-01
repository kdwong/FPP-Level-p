import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPositions
import AlgebraicFPP.PlaneSpinMinimum
import AlgebraicFPP.IntegralFlagFullTurn

/-! Positions of the integral compact types on the selected orthogonal factor. -/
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


open SectionSeven

/-- Occurrence of the selected type is independent of the realization
of its highest weight.  Only types occurring in the first factor are
needed in the descent along the product cover. -/
theorem retained_positions_of_cover
    (K : ABPTV.CompactRealization A) (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (hn : D'.HasKillingNorm)
    (H : CoveredFactor D X μ η h23 D' r η' (P'.pairCoordinatesConjugation hP) J)
    (ho : U.Occurs J.coaction) (hw : D'.IsHighestWeight U η') :
    RetainedPositions D X μ η h23 D' r η' hP J := by
  intro _ _ V hv k _
  have hout : V.Occurs J.coaction := by
    letI := U.isotypic_nontrivial_of_occurs J.coaction ho
    obtain ⟨⟨v,hv'⟩,hne⟩ := exists_ne (0 : U.isotypic J.coaction)
    have hy := D'.same_highest_isotypic K.algebraicPoints hc
      (D'.compact_root_action hn) hw hv J.coaction hv'
    exact leviType_occurs_of_mem_isotypic ⟨V.dim,V.action,V.simple⟩ J.coaction
      hy (fun hz ↦ hne (Subtype.ext hz))
  exact ⟨hout,fun _ _ hτ hocc ↦ H.position k hout hv hocc hτ⟩

#print axioms retained_positions_of_cover
end ClassicalFPP.SectionSix
