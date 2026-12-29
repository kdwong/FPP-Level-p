import SharedGK.Modules.Basic
import ClassicalFPP.RestrictionSquareEquality
import ClassicalFPP.PrescribedLeviCohomologySurvival
import ClassicalFPP.LowestCompactTensorExactness
import ClassicalFPP.GradedExactnessRestriction

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "R" => Q.noncompactRadicalDegree
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints

section PairCoefficient

open ClassicalFPP.Representations

variable (M : Representations.{u} P.pairCoordinates)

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
  refine Q.gradedExactness_of_subquotients hB (restrictCompact Q.compactPairRestriction M)
    hC (U := Fin τ.dim → ℂ) _
    (RationalInduction.restriction_square P.k Q.compactPairRestriction
      (Q.compactLiePairRestriction hC) rfl (P.compactLiePair_adjoint hC)
      (Q.compactLieAtLeviGroup_adjoint hC) (P.compactLiePair_inclusion hC)
      (Q.compactLieAtLeviGroup_inclusion hC) M) hredB a r ?_
  intro S W _ _ _ _ _ _ i p hi hp
  exact C.compactNilradicalTensorMultiplicityExact_of_pairCostBound M hredA hredB μ ξ lambdaA
    hbound τ hτ hshift hlambda hcontains a r hr i p hi hp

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
  refine Q.gradedExactness_of_subquotients hB (restrictCompact Q.compactPairRestriction M)
    hC (U := Fin τ.dim → ℂ) _
    (RationalInduction.restriction_square P.k Q.compactPairRestriction
      (Q.compactLiePairRestriction hC) rfl (P.compactLiePair_adjoint hC)
      (Q.compactLieAtLeviGroup_adjoint hC) (P.compactLiePair_inclusion hC)
      (Q.compactLieAtLeviGroup_inclusion hC) M) hredB a r ?_
  intro S W _ _ _ _ _ _ i p hi hp
  exact C.compactNilradicalTensorMultiplicityExact_of_pairGradingBound_offBoundary M hredA hredB μ ξ lambdaA
    hbound hμdom τ hτ hshift hlambda hcontains a r (Or.inl hr) i p hi hp

end PairCoefficient

end ClassicalFPP.BottomLayerCartan
