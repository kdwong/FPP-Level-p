import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOriginalPositiveIntervalShift
import ClassicalFPP.SectionSixUnitaryPlaneShifts
import ClassicalFPP.SectionSixUnitaryNilradical

/-! The unitary nilradical comparison for the prescribed original Levi lowest weight. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [ρP : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {X : HC.{u} ρP.pair} {μ lambdaA : C.Weight}
  (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)

/-- The common translation on an actual first-row Cartan plane. Both shifts
are traces of the respective noncompact nilradical actions. -/
theorem signature_prescribed_unitary_translation_first_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (i : I) (hi : 0 < a i) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (Pi.single i 1) (fun _ ↦ 0)) :
    (μ T + Fintype.card I - 1 + Fintype.card E - LinearMap.trace ℂ
      (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (Pi.single i 1) (fun _ ↦ 0))) - Z.lowestWeight T =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + Fintype.card E + Fintype.card F := by
  rw [signature_prescribed_lowest_positive_first_plane E I F K Q C Z hθ a b hb hgrading i hi T hT]
  exact unitary_orthogonal_first_inducing_translation a b i (μ T) (Fintype.card E) (Fintype.card F)

theorem signature_prescribed_unitary_translation_second_plane
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (k : K) (hk : 0 < b k) (T : D.h)
    (hT : ((T : P.k) : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K (fun _ ↦ 0) (Pi.single k 1)) :
    (μ T + Fintype.card K - 1 + Fintype.card F - LinearMap.trace ℂ
      (unitaryPositiveNoncompactMatrices a b)
      (unitaryNilradicalCartanAction a b (fun _ ↦ 0) (Pi.single k 1))) - Z.lowestWeight T =
      (Fintype.card I : ℂ) + Fintype.card K - 1 + Fintype.card E + Fintype.card F := by
  rw [signature_prescribed_lowest_positive_second_plane E I F K Q C Z hθ a ha b hgrading k hk T hT]
  exact unitary_orthogonal_second_inducing_translation a b k (μ T) (Fintype.card E) (Fintype.card F)

end ClassicalFPP.SectionSix
