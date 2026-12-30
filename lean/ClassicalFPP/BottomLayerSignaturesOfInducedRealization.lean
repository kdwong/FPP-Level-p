import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.BottomLayerSignatureTransport
import ClassicalFPP.BottomLayerInducingIsotypicForm

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxRecDepth 4500
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

variable {A₀ B g₀ ι κ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  {C : BottomLayerCartan d Q} {X : Langlands.HarishChandra.HC.{0} ρX.pair} {μ lambdaA : C.Weight}
  (Z : CorrespondingLeviDatum C X μ lambdaA)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  [EnoughProjectives (Representations.{0} Q.ambientPair)]
  [EnoughProjectives (Representations.{0} (Q.compactOppositeParabolicPair C.ambientPoints C.leviPoints))]
  [EnoughProjectives (Representations.{0} (Q.compactLieAtLeviGroup C.ambientPoints))]

local notation "I" => Q.rightCohomologicalInduction Q.degree Z.inducing
local notation "BL" => LinearMap.range (linearMap
  (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints Z.inducing C.leviPoints))
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint

include D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ in
/-- The simultaneous signature conclusion holds when the selected
constituent identifies with the induction, the bottom-layer images
correspond, and the eligible shifted highest weights are realized by
ambient compact types. -/
theorem hasBottomLayerSignatures_of_induced_realization
    [IsIso (Q.normalizedOppositeToCoinduced Z.inducing)]
    (hsep : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ (I))
    (himage : (BL).map (linearMap e.inv) ≤
      Z.realization.bottomLayerImage C.ambientPoints C.leviPoints)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (δ₀ : CompactType A₀) (hδ₀ : d.IsHighestWeight δ₀ μ)
    (href : ∀ δ : CompactType A₀,
      ∃ p : (P.compactTypeGKModule C.ambientPoints δ).InvariantHermitianForm
          (P.compactLiePairConjugation C.ambientPoints C.realAdjoint),
        ∀ v : (P.compactTypeGKModule C.ambientPoints δ).V, v ≠ 0 → 0 < (p.toForm v v).re)
    (hweights : ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
      C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
      ∃ σ : CompactType A₀, d.IsHighestWeight σ (μ + Δ)) :
    Z.HasBottomLayerSignatures := by
  refine Z.hasBottomLayerSignatures_of_induced_realization_of_nondegenerate_lowest
    D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ hsep hX e himage φ δ₀ hδ₀ href ?_ hweights
  intro b hb
  obtain ⟨p, hp⟩ := href δ₀
  exact Q.inducingIsotypic_nondegenerate_of_shifted_highestWeight S hS
    C.ambientPoints C.leviPoints j₀ hj₀ Z.inducing C.realAdjoint b C φ hb δ₀ Z.lowestType
    μ Z.lowestWeight hδ₀ Z.lowest.2.1 Z.weight_shift p hp

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
