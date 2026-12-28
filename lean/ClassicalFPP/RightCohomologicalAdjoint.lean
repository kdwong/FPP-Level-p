import ClassicalFPP.ZuckermanAdjointAction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Representations Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private abbrev ambientAdjointModule (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] :
    Representations.{u} P.pairCoordinates :=
  adjointModule (A := Coord) (g := 𝔤) P.pairCoordinates P.preservesBracket P.adjoint_differential

local notation "T" => ambientAdjointModule P
local notation "ρ" => Q.compactPairRestriction

local instance cartanAdjoint_finiteDimensional : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

local instance cartanRestrictedAdjoint_finiteDimensional :
    FiniteDimensional ℂ (restrictCompact (ρ) (T)).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

local notation "ν" => restrictedAdjointAction (C := Coord) (B := B) (g := 𝔤)
  (P := P.pairCoordinates) (Q := Q.ambientPair) (ρ) P.preservesBracket P.adjoint_differential hB
local notation "νᵛ" => transposeTensorEvaluation hB (restrictCompact (ρ) (T)) (ν)

private abbrev normalizedCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z

set_option maxHeartbeats 500000 in
/-- The Lie action on normalized right cohomological induction is computed by
the transpose of the action on its normalized coinduced coefficient. -/
theorem rightCohomologicalInduction_adjointAction (Z : Representations.{u} Q.leviPair)
    (I : CategoryTheory.InjectiveResolution (normalizedCoefficient Q Z)) (n : ℕ) :
    (adjointActionCurried (A := Coord) (g := 𝔤)
      P.pairCoordinates P.preservesBracket P.adjoint_differential hC).app
        (Q.rightCohomologicalInduction n Z) ≫
      (zuckermanDerivedTensorDualIsoObj (C := Coord) (B := B) (g := 𝔤)
        (P := P.pairCoordinates) (Q := Q.ambientPair) (ρ) hC hB (T)
        P.preservesBracket Q.ambient_preservesBracket
        (normalizedCoefficient Q Z) I n).hom =
          (zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
            Q.restriction.toCoalgHom.toLinearMap n).map ((νᵛ).app (normalizedCoefficient Q Z)) :=
  zuckermanDerived_adjointAction (C := Coord) (B := B) (g := 𝔤)
    (P := P.pairCoordinates) (Q := Q.ambientPair) (ρ) P.preservesBracket P.adjoint_differential hC hB
    Q.ambient_preservesBracket (normalizedCoefficient Q Z) I n

end ClassicalFPP.ProperThetaStableParabolic
