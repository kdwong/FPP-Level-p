import ClassicalFPP.CompactBottomLayerIsotypicRange

noncomputable section

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (hreal : P.AdjointDefinedOverReal)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

/-- A single normalized derived comparison gives positivity on every full
compact Hom-evaluation image, simultaneously for all irreducible compact types. -/
theorem exists_uniform_compactBottomLayer_positive_on_range
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    ∃ HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ,
        ∃ E : (BK) ≅ (RK),
          Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
            (Q.compactLeviOppositeDualDeterminant hC hB φ) E ∧
          ∀ (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
            (hT : T.IsIrreducible)
            (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
            (hbT : bT.toForm.Nondegenerate)
            (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
            (hd : 0 < Module.finrank ℂ T.V),
            ∀ y ∈ LinearMap.range (homTensorEvaluation T ((BK).obj (UM))),
              y ≠ 0 →
                0 < ((Q.compactBottomLayerSignedDerivedForm D hD hDfin S hS hSfin
                  hC hB i₀ h₀ j₀ hj₀ Z hreal HA E) y y).re := by
  obtain ⟨HA, hHA⟩ := Q.exists_normalizedBottomLayerQuotientLeviPairing
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z hreal bZ
  refine ⟨HA, fun φ ↦ ?_⟩
  obtain ⟨E, hE, hpair⟩ := hHA φ
  refine ⟨E, hE, fun T _ hT bT hbT hposT hd ↦ ?_⟩
  intro y hy hne
  rw [← Q.compactBottomLayerLeviTensorEvaluation_range
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T] at hy
  exact Q.compactBottomLayerSignedDerivedForm_positive_on_range
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA
    E bT hposT (hpair T hT bT hbT hposT) hposZ hd y hy hne

end ClassicalFPP.ProperThetaStableParabolic
