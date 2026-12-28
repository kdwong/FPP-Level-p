import ClassicalFPP.PrescribedLeviLowestCohomologySurvival
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCPrescribedLeviCohomologySurvival

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "R" => Q.noncompactRadicalDegree
local notation "Y" => Representations.restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints

section PairCoefficient

open ClassicalFPP.Representations

variable (M : Representations.{u} P.pairCoordinates)

end PairCoefficient

abbrev prescribedLevi_gradedExactness_below_top_of_costBound_hc :=
  C.prescribedLevi_gradedExactness_below_top_of_pairCostBound (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

theorem prescribedLevi_gradedExactness_below_top_of_lowest_hc
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, r < R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (Y) hC (Fin τ.dim → ℂ) a r :=
  C.prescribedLevi_gradedExactness_below_top_of_costBound_hc X hredA hredB μ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ) hlambda hcontains

theorem prescribedLevi_gradedExactness_of_lowest_hc
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, a + r + 1 = R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (Y) hC (Fin τ.dim → ℂ) a r := by
  intro τ ξ hτ hshift a r hr
  exact C.prescribedLevi_gradedExactness_below_top_of_lowest_hc X hredA hredB δ μ lambdaA
    hlow hδ hlambda hcontains τ ξ hτ hshift a r (by omega)

/-- The shifted lowest compact Levi type survives in nilradical cohomology
under linear reductivity of the two compact groups. -/
theorem exists_prescribedLeviType_in_nilradicalCohomology_of_lowest_hc
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) ∧
      τ.Occurs (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R).coaction :=
  C.exists_prescribedLeviType_in_nilradicalCohomology_of_gradedExactness_hc X
    (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 hlambda hcontains
    (C.prescribedLevi_gradedExactness_of_lowest_hc X hredA hredB δ μ lambdaA
      hlow hδ hlambda hcontains)

end ClassicalFPP.BottomLayerCartan
