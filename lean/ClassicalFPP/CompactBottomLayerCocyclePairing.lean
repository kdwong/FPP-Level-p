import ClassicalFPP.CompactBottomLayerContraction
import ClassicalFPP.CompactBottomLayerCoefficientPairing

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "M" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "C" => P.k.comap Q.u.incl
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "cW" => quotientAdjointComodule (H) (M) (HP) (hi) hB
local notation "jN" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inr ℂ (C) (N))

local instance cocyclePairingRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (Q.compactLiePairRestriction hC) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "HD" => restrictedHermitianDual (UM) (γ) hB (hM)
local notation "bH" => InvariantHermitianForm.toDualMorphism (HU) hB (hM)
local notation "YH" => tensorProduct (HD) (TD) hB
local notation "gZ" => Q.compactBottomLayerGeneratorComoduleHom hC hB Z
local notation "εφ" => Q.compactLeviOppositeDualDeterminant hC hB φ
local notation "FH" => Q.compactBottomLayerAbsoluteDualityHom hC hB Z T (HD) (bH) D hD i₀ h₀ (εφ)
local notation "ℓ" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z (ℓ) (hℓ) (hℓ₁)
local notation "cH" => compactPairRelativeCoefficientChainMap (H) (M) (HP) (hM) (hi) hB
  (CategoryTheory.Functor.map (tensorRight (TD) hB) (bH))
local notation "G" => (FU) ≫ (cH)
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "L" => relativePairCochainComplex (H) (M) (HP) (hM) (hi) hB (hinc) (hder) (YH) (hH)
local notation "dH" => Q.compactLeviUntwistedDualityCyclesMap hC hB D hD i₀ h₀ (YH) (εφ)
local notation "Det" => Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W))

/-- The exact scalar evaluation of the actual complementary coefficient
cocycle on a complete finite nilradical cycle representative. -/
def HasNormalizedBottomLayerCocyclePairing : Prop :=
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  ∀ {α : Type u} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
    (z : α → Z.V) (t₀ : α → (TD).V) (ξ : (A).cycles Q.degree),
    (A).iCycles Q.degree ξ = ∑ a ∈ s,
      compactAbsoluteChainProjection (cN) (CY).coaction Q.degree
        (w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a)) →
    ∀ (y : Fin Q.degree → N) (v : Z.V) (t : T.V),
      Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
        (((L).iCycles Q.degree ((dH) (HomologicalComplex.cyclesMap (G) Q.degree ξ))).val
          (fun i ↦ (γ).lie ((y i).val.val : P.k))) =
        Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
          (exteriorPower.ιMulti ℂ Q.degree y ⊗ₜ[ℂ] v) t
          (CompactHecke.averageAtTrivial (V := Chains (N) (CY).V Q.degree) D hD i₀ (∑ a ∈ s, w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a)))

/-- The proved averaged coefficient pairing computes the original
complementary cocycle, with its actual coefficient morphism and cycle map. -/
theorem hasNormalizedBottomLayerCocyclePairing_of_averagedCoefficient
    (hnorm : Q.HasNormalizedAveragedCoefficientPairing hC hB Z T D hD i₀ h₀ hreal φ bZ HA) :
    Q.HasNormalizedBottomLayerCocyclePairing hC hB Z T D hD i₀ h₀ hreal φ bZ HA := by
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  letI := rationalChainComodule (cW)
    (determinantCoefficientComodule (cW) (YH).coaction hB (Module.finrank ℂ (W))) Q.degree
  intro α s w z t₀ ξ hξ y v t
  let original : Chains (N) (CY).V Q.degree := ∑ a ∈ s, w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a)
  let transferred : Chains (W) ((Det) ⊗[ℂ] (YH).V) Q.degree :=
    ∑ a ∈ s, exteriorPower.map Q.degree (jN) (w a) ⊗ₜ[ℂ]
      ((εφ).symm 1 ⊗ₜ[ℂ] (linearMap (bH) ((gZ) (z a)) ⊗ₜ[ℂ] t₀ a))
  have hf : ((FH) Q.degree) original = transferred := by
    simp only [original, transferred, map_sum,
      Q.compactBottomLayerAbsoluteDualityHom_tmul hC hB Z T (HD) (bH) D hD i₀ h₀ (εφ)]
    rfl
  have hd := Q.compactBottomLayerCoefficientDualityCyclesMap_sum hC hB D hD i₀ h₀ (εφ)
    T Z (ℓ) (hℓ) (hℓ₁) (HD) (bH) s w z t₀ ξ hξ (fun i ↦ (γ).lie ((y i).val.val : P.k))
  change ((L).iCycles Q.degree ((dH) (HomologicalComplex.cyclesMap (G) Q.degree ξ))).val
      (fun i ↦ (γ).lie ((y i).val.val : P.k)) =
    determinantChainContraction (Module.finrank ℂ (W)) Q.degree Q.degree
      (CompactHecke.averageAtTrivial D hD i₀ transferred)
      (fun i ↦ (H).toSubmodule.mkQ ((γ).lie ((y i).val.val : P.k))) at hd
  have hv := congrArg (Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t) hd
  change Q.compactBottomLayerHermitianTensorEvaluation hC hB Z T hreal v t
      (((L).iCycles Q.degree ((dH) (HomologicalComplex.cyclesMap (G) Q.degree ξ))).val
        (fun i ↦ (γ).lie ((y i).val.val : P.k))) =
    Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t
      (CompactHecke.averageAtTrivial D hD i₀ transferred) at hv
  have he := congrArg (fun a : Chains (W) ((Det) ⊗[ℂ] (YH).V) Q.degree ↦
    Q.compactBottomLayerContractionEvaluation hC hB Z T hreal y v t
      (CompactHecke.averageAtTrivial D hD i₀ a)) hf.symm
  exact hv.trans (he.trans (hnorm y v t original))

/-- One original opposite-induced Hermitian form normalizes the actual
complementary cocycles for every finite compact type and determinant coordinate. -/
theorem exists_normalizedBottomLayerCocyclePairing :
    ∃ HA₀ : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ (T₀ : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T₀.V]
        (φ₀ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ),
        Q.HasNormalizedBottomLayerCocyclePairing hC hB Z T₀ D hD i₀ h₀ hreal φ₀ bZ HA₀ := by
  obtain ⟨HA₀, hnorm⟩ := Q.exists_normalizedAveragedBottomLayerCoefficientPairing hC hB Z D hD i₀ h₀ hreal bZ
  refine ⟨HA₀, ?_⟩
  intro T₀ _ φ₀
  exact Q.hasNormalizedBottomLayerCocyclePairing_of_averagedCoefficient hC hB Z T₀ D hD i₀ h₀
    hreal φ₀ bZ HA₀ (hnorm T₀ φ₀)

end ClassicalFPP.ProperThetaStableParabolic
