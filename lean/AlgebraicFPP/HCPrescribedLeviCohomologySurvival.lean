import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.NilradicalGradedSurvival
import ClassicalFPP.PrescribedLeviTopNilradicalType
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCPrescribedLeviTopNilradicalType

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
local notation "J" => Q.nilradicalComplexAtLevi C.leviPoints (Y)

/-- The determinant-shifted compact Levi type occurs in the prescribed
nilradical cohomology if its lower graded multiplicity cochains are exact
in the total degree of an incoming coboundary. -/
theorem exists_prescribedLeviType_in_nilradicalCohomology_of_gradedExactness_hc
    (hred : 0 < R → IsLinearlyReductive.{u, u} B) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hex : ∀ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ → μ = ξ + C.noncompactShift →
      ∀ a r, a + r + 1 = R →
        let _ := τ.action
        Q.GradedNilradicalMultiplicityExact C.leviPoints (Y) C.ambientPoints
          (Fin τ.dim → ℂ) a r) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) ∧
      τ.Occurs (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R).coaction := by
  obtain ⟨τ, ξ, hτ, hshift, f₀, hf₀, hF₀⟩ :=
    C.exists_compactLeviType_in_topNilradicalCocycles_hc X δ μ hδ hocc
  refine ⟨τ, ξ, hτ, hshift, C.isLeviLambdaA_of_weightShift μ ξ lambdaA hlambda hcontains hshift, ?_⟩
  let U := Fin τ.dim → ℂ
  let _ := τ.action
  have lift (n : ℕ) (hn : n = R) :
      let _ := ((J).term n).coaction
      ∀ (f : Q.nilradicalMultiplicityCochain C.leviPoints (Y) U n),
        Function.Injective f →
        (∀ v, f v ∈ Q.nilradicalCochainFiltration C.leviPoints (Y) n R ∧ (J).d n (f v) = 0) →
        τ.Occurs (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R).coaction := by
    subst n
    intro c f hfi hF
    let _ := ((J).term (R + 1)).coaction
    obtain ⟨u, hu⟩ := @exists_ne U τ.simple.1 0
    have hf : f ≠ 0 := by
      intro h
      apply hu
      apply hfi
      rw [h]
      rfl
    have hdf : Q.nilradicalMultiplicityDifferential C.leviPoints (Y) (U := U) R f = 0 := by
      apply TauCeti.Comodule.Hom.ext
      exact fun v ↦ (hF v).2
    exact Q.exists_nonzero_nilradicalCohomologyMap_of_gradedExactness C.leviPoints (Y)
      C.ambientPoints R hred (hex τ ξ hτ hshift) f hf hdf (fun v ↦ (hF v).1)
  exact lift (0 + R) (Nat.zero_add _) f₀ hf₀ hF₀

/-- If the transverse nilradical has dimension zero, the prescribed type
survives in degree zero without any graded exactness hypothesis. -/
theorem exists_prescribedLeviType_in_nilradicalCohomology_of_zero_transverseDegree_hc
    (hR : R = 0) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight),
      C.IsLeviHighestWeight τ ξ ∧ μ = ξ + C.noncompactShift ∧
      C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) ∧
      τ.Occurs (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R).coaction := by
  refine C.exists_prescribedLeviType_in_nilradicalCohomology_of_gradedExactness_hc X
    (fun h ↦ (Nat.not_lt_zero _ (hR ▸ h)).elim) δ μ lambdaA hδ hocc hlambda hcontains ?_
  intro τ ξ hτ hshift a r h
  exact (Nat.succ_ne_zero _ (h.trans hR)).elim

end ClassicalFPP.BottomLayerCartan
