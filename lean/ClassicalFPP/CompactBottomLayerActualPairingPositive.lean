import ClassicalFPP.CompactBottomLayerPairingPositive

noncomputable section

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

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
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))

local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HU" => Q.oppositeInducedCompactHermitianForm hC Z hreal HA
local notation "bH" => InvariantHermitianForm.toDualMorphism HU hB hM
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin r hK hM Q.degree
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "ℓC" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hℓC" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hℓC₁" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "η" => Representations.hermitianInductionComparison r hK hM γK hC γ hB
  (fun _ ↦ rfl) (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (PairHecke.bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hK hM)
  (PairHecke.completedRestrictionDualIso D hD hDfin S hS hSfin r hK hM hC hB)
local notation "δ" => PairHecke.derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hK hM
  γK hC γ hB ℓC hℓC hℓC₁ ℓ hℓ hℓ₁ η Q.degree
local notation "formMap" => PairHecke.bernsteinDerivedFormMap D hD hDfin S hS hSfin
  r hK hM γK hC γ hB
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB OT
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ ℓ hℓ hℓ₁

local instance compactActualQuotientCoaction : TauCeti.Comodule ℂ B (QT) :=
  Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT

variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

/-- The actual normalized derived pairing is positive on each nonzero
decomposable bottom-layer vector, after its fixed cohomological sign. -/
theorem normalizedBottomLayerPairing_positive_on_type_vector
    (E : (BK) ≅ (RK))
    (bT : T.InvariantHermitianForm γK)
    (hposT : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hpair : Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT)
    (hs : Nontrivial (QT) ∧
      ∀ U₀ : TauCeti.Subcomodule ℂ B (QT), U₀ = ⊥ ∨ U₀ = ⊤)
    (hposZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re)
    (f : T ⟶ (BK).obj (UM))
    (hf : ((Phi).hom f) ≠ 0)
    (t : T.V) (ht : t ≠ 0) :
    0 < (hermitianCohomologySign Q.degree •
      restrictedHermitianFunctorEvaluation ((BK).obj (UM)) γK hC hK
        (linearMap ((formMap) E δ bH) (linearMap f t)) (linearMap f t)).re := by
  have hdiag := Q.normalizedBottomLayerQuotientPairing_multiplicityForm
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E bT hposT
    hpair f f t t
  rw [hdiag]
  exact Q.compactBottomLayerMultiplicity_signed_positive hC hB Z T hreal φ bZ
    bT hposT hs hposZ ((Phi).hom f) hf t ht

end ClassicalFPP.ProperThetaStableParabolic
