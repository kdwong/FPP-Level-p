import ClassicalFPP.ConnectedHarishChandraCharacter
import ClassicalFPP.ConnectedPairCentralCharacter
import ClassicalFPP.PrescribedLeviCohomologySurvival
import ClassicalFPP.PrescribedNilradicalSubquotient
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCConnectedHarishChandraCharacter
import AlgebraicFPP.HCPrescribedLeviCohomologySurvival

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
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
local notation "H" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R
local notation "Z" => Subalgebra.center ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Lower graded exactness yields an irreducible subquotient of nilradical
cohomology containing the prescribed compact Levi type. The central
projection acts on this subquotient by the ambient infinitesimal character. -/
theorem exists_prescribedLeviNilradicalSubquotient_of_gradedExactness_hc
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hred : 0 < R → IsLinearlyReductive.{u, u} B)
    (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hex : ∀ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ → μ = ξ + C.noncompactShift →
      ∀ a r, a + r + 1 = R →
        let _ := τ.action
        Q.GradedNilradicalMultiplicityExact C.leviPoints (Y) C.ambientPoints
          (Fin τ.dim → ℂ) a r) :
    ∃ (L : Representations.{u} Q.leviPair) (τ : LeviCompactType B) (ξ : C.Weight)
      (χ : Z (U (ℂ ⊗[ℝ] g₀)) →ₐ[ℂ] ℂ) (ψ : Z (U Q.l) →ₐ[ℂ] ℂ),
      L.IsIrreducible ∧ Representations.IsSubquotient L H ∧
      τ.Occurs L.coaction ∧ C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) ∧
      HasInfinitesimalCharacter X.obj.lieAction χ ∧ HasInfinitesimalCharacter L.action ψ ∧
      ∀ z : Z (U (ℂ ⊗[ℝ] g₀)), ψ (Q.invariantCentralProjection z) = χ z := by
  obtain ⟨τ, ξ, hτ, hshift, hlambdaLevi, hτH⟩ :=
    C.exists_prescribedLeviType_in_nilradicalCohomology_of_gradedExactness_hc X
      hred δ μ lambdaA hδ hocc hlambda hcontains hex
  obtain ⟨χ, hχ⟩ := ABPTV.exists_infinitesimalCharacter_of_connected X hX
    C.ambientPoints C.ambientConnected
  obtain ⟨L, hL, hsub, hoccL, hprojection⟩ := Q.exists_irreducibleNilradicalSubquotient_of_occurs
    C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R τ hτH χ hχ
  obtain ⟨ψ, hψ⟩ := C.exists_infinitesimalCharacter_of_leviIrreducible L hL
  exact ⟨L, τ, ξ, χ, ψ, hL, hsub, hoccL, hτ, hshift, hlambdaLevi, hχ, hψ, hprojection ψ hψ⟩

end ClassicalFPP.BottomLayerCartan
