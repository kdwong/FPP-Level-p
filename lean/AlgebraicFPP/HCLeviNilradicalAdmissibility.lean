import ClassicalFPP.GradedFinitenessRestriction
import SharedGK.Modules.Basic
import ClassicalFPP.LeviNilradicalAdmissibility
import AlgebraicFPP.HCForms

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

open private finite_coordinateHom_of_lift
  from ClassicalFPP.LeviNilradicalAdmissibility

set_option maxHeartbeats 600000
universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "Y" => Representations.restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
local notation "K" => (Representations.restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
/-- Nilradical cohomology of an admissible ambient Harish–Chandra module
has finite compact Levi multiplicities in every degree. -/
theorem finite_nilradicalCohomologyHom_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (hl₁ : l 1 = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B U) (n : ℕ) :
    letI := c
    letI := (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) n).coaction
    Module.Finite ℂ (Hom ℂ B U (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) n).V) := by
  let _ := c
  apply Q.finite_nilradicalCohomologyMultiplicity_of_graded hB (Y) hA (U := U) hredB n
  intro a r _
  refine Q.gradedFiniteness_of_compact hB (Y) hA (U := U) _
    (RationalInduction.restriction_square P.k Q.compactPairRestriction
      (Q.compactLiePairRestriction hA) rfl (P.compactLiePair_adjoint hA)
      (Q.compactLieAtLeviGroup_adjoint hA) (P.compactLiePair_inclusion hA)
      (Q.compactLieAtLeviGroup_inclusion hA) (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X))
    hredB a r ?_
  intro W _ _ _ d
  apply C.finite_compactNilradicalTensorHom hredA hredB l hl hl₁ (K) _ a c d
  rw [Representations.restrictLieFunctor_coaction]
  exact ABPTV.admissible (P := P) ρX X

/-- Every irreducible subquotient of actual nilradical cohomology is
a Harish–Chandra module for the original Levi pair. -/
theorem nilradicalCohomologySubquotient_isHarishChandra_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (hl₁ : l 1 = 1)
    (n : ℕ) (L : Representations.{u} Q.leviPair) (hL : L.IsIrreducible)
    (hsub : Representations.IsSubquotient L (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) n)) :
    L.IsHarishChandra := by
  apply Representations.harishChandra_of_simple_subquotient hL hsub
  intro m c _
  have hf := C.finite_nilradicalCohomologyHom_hc X hredA hredB l hl hl₁
    (transport c (ULift.moduleEquiv : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))) n
  exact finite_coordinateHom_of_lift m c (Q.nilradicalCohomology hB (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) n).coaction hf

end ClassicalFPP.BottomLayerCartan
