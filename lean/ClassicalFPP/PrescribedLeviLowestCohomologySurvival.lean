import ClassicalFPP.PrescribedLeviCohomologySurvival
import ClassicalFPP.LowestCompactTensorExactness
import ClassicalFPP.GradedNilradicalThresholdExactness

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
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : HarishChandraAction P V)

local notation "R" => Q.noncompactRadicalDegree
local notation "Y" => GKModule.restrictCompact Q.compactPairRestriction X.toGKModule
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints

section PairCoefficient

open ClassicalFPP.GKModule

variable (M : GKModule.{u} P.pairCoordinates)

/-- For the prescribed shifted Levi weight, the graded multiplicity
cochains below the top transverse degree are exact. -/
theorem prescribedLevi_gradedExactness_below_top_of_pairCostBound
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, r < R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (restrictCompact Q.compactPairRestriction M) hC (Fin τ.dim → ℂ) a r := by
  intro τ ξ hτ hshift a r hr
  let _ := τ.action
  apply Q.gradedNilradicalMultiplicityExact_of_thresholdQuotients hB (restrictCompact Q.compactPairRestriction M) hC hredB a r
  intro s
  let _ := Q.transverseExteriorDualCoaction hB hC r
  let W := Q.transverseExteriorDualSpectralSubcomodule hB hC r {z : ℂ | s ≤ z.re}
  let _ := W.instComodule
  let H := Q.transverseExteriorDualHigherSubmodule hB hC r s
  let _ := Q.transverseExteriorDualGradeCoaction hB hC r s
  exact C.compactNilradicalTensorMultiplicityExact_of_pairCostBound M hredA hredB μ ξ lambdaA
    hbound τ hτ hshift hlambda hcontains a r hr W.subtype
    (RationalComodule.quotientMap H) Subtype.val_injective H.toSubmodule.mkQ_surjective

theorem prescribedLevi_gradedExactness_below_top_of_pairGradingBound
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (μ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs M.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (hμdom : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (μ (D.coroot α)).re)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, r < R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (restrictCompact Q.compactPairRestriction M) hC (Fin τ.dim → ℂ) a r := by
  intro τ ξ hτ hshift a r hr
  let _ := τ.action
  apply Q.gradedNilradicalMultiplicityExact_of_thresholdQuotients hB (restrictCompact Q.compactPairRestriction M) hC hredB a r
  intro s
  let _ := Q.transverseExteriorDualCoaction hB hC r
  let W := Q.transverseExteriorDualSpectralSubcomodule hB hC r {z : ℂ | s ≤ z.re}
  let _ := W.instComodule
  let H := Q.transverseExteriorDualHigherSubmodule hB hC r s
  let _ := Q.transverseExteriorDualGradeCoaction hB hC r s
  exact C.compactNilradicalTensorMultiplicityExact_of_pairGradingBound_offBoundary M hredA hredB μ ξ lambdaA
    hbound hμdom τ hτ hshift hlambda hcontains a r (Or.inl hr) W.subtype
    (RationalComodule.quotientMap H) Subtype.val_injective H.toSubmodule.mkQ_surjective

end PairCoefficient

abbrev prescribedLevi_gradedExactness_below_top_of_costBound :=
  C.prescribedLevi_gradedExactness_below_top_of_pairCostBound X.toGKModule

theorem prescribedLevi_gradedExactness_below_top_of_lowest
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, r < R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (Y) hC (Fin τ.dim → ℂ) a r :=
  C.prescribedLevi_gradedExactness_below_top_of_costBound X hredA hredB μ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ) hlambda hcontains

theorem prescribedLevi_gradedExactness_of_lowest
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∀ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ →
      μ = ξ + C.noncompactShift → ∀ a r, a + r + 1 = R →
        letI := τ.action
        Q.GradedNilradicalMultiplicityExact hB (Y) hC (Fin τ.dim → ℂ) a r := by
  intro τ ξ hτ hshift a r hr
  exact C.prescribedLevi_gradedExactness_below_top_of_lowest X hredA hredB δ μ lambdaA
    hlow hδ hlambda hcontains τ ξ hτ hshift a r (by omega)

/-- The shifted lowest compact Levi type survives in nilradical cohomology
under linear reductivity of the two compact groups. -/
theorem exists_prescribedLeviType_in_nilradicalCohomology_of_lowest
    (hredA : IsLinearlyReductive.{u, u} (ℂ ⊗[ℝ] A₀))
    (hredB : IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) ∧
      τ.Occurs (Q.nilradicalCohomology C.leviPoints X.toGKModule R).coaction :=
  C.exists_prescribedLeviType_in_nilradicalCohomology_of_gradedExactness X
    (fun _ ↦ hredB) δ μ lambdaA hδ hlow.1 hlambda hcontains
    (C.prescribedLevi_gradedExactness_of_lowest X hredA hredB δ μ lambdaA
      hlow hδ hlambda hcontains)

end ClassicalFPP.BottomLayerCartan
