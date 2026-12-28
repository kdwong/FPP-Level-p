import ClassicalFPP.CompactBernsteinComparison
import ClassicalFPP.CompactLeviTangentPair
import ClassicalFPP.BernsteinCompactRelativeHomology

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Representations Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC

private abbrev restrictedCompactType (T : Representations.{u} KPair) : Representations.{u} MPair :=
  restrictCompact (r) T

private abbrev restrictInducedCompact (n : ℕ) (Z : Representations.{u} Q.leviPair) : Representations.{u} KPair :=
  (restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)).obj
    (Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z)

private abbrev compactNormalizedCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} MPair :=
  (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))

set_option maxHeartbeats 1000000 in
/-- Compact multiplicities of normalized left cohomological induction are computed by
relative Chevalley–Eilenberg homology with the normalized opposite coefficient. -/
def leftCohomologicalInduction_compactHomIsoRelativeHomology
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI : FiniteDimensional ℂ (restrictedCompactType Q hC T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
    ModuleCat.of ℂ (T ⟶ restrictInducedCompact Q D hD hDfin S hS hSfin hC n Z) ≅
      (LieCochain.compactPairRelativeChainComplex (Q.compactLeviTangent hC) (MPair) (HPair)
        (Q.compactLieAtLeviGroup_preservesBracket hC) (Q.compactLeviTangentPair_adjoint hC hB)
        hB ((tensorRight (finiteDualModule hB (restrictedCompactType Q hC T)) hB).obj
          (compactNormalizedCoefficient Q hC Z))).homology n := by
  letI : EnoughProjectives (Representations.{u} MPair) :=
    PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
  let V := compactNormalizedCoefficient Q hC Z
  let J := ProjectiveResolution.of V
  let e := Q.leftCohomologicalInduction_compactLieIso D hD hDfin S hS hSfin hC hB l hl h₁ n Z
  exact ((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso e ≪≫
    PairHecke.bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
      (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC)
      hC hB T (P.compactLiePair_full hC) i₀ h₀ (Q.compactLeviTangent hC) (HPair)
      (Q.compactLeviTangentPair_adjoint hC hB) (Q.compactLeviTangentPair_inclusion hC hB)
      (Q.compactLieAtLeviGroup_adjoint_differential hC) (Q.compactLeviTangentPair_full hC hB)
      l hl h₁ V J n

end ClassicalFPP.ProperThetaStableParabolic
