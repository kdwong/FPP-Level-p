import ClassicalFPP.CompactBottomLayerQuotientPairing

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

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
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (Representations.action (Q.normalizedLevi Z)) Q.oppositeLeviProjection)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4500 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact quotient pairing holds for any invariant opposite-induced
form whose restriction to the inducing generators equals the Levi form. -/
theorem quotientLeviBottomLayerPairing_of_normalizedRestriction
    (hreal : P.AdjointDefinedOverReal)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
    (HA : (I).InvariantHermitianForm (Q.ambientPairConjugation hreal))
    (hgen : ∀ v w : Z.V, HA.toForm (j v) (j w) = bZ.toForm v w)
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (hT : T.IsIrreducible)
    (bT : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hnd : bT.toForm.Nondegenerate)
    (hp : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) :
    Q.HasQuotientLeviBottomLayerPairing D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hp := by
  let U := Q.oppositeInducedCompactSubmodule hC Z
  let g := Q.compactBottomLayerGeneratorComoduleHom hC hB Z
  have hg (z : Z.V) : U.inclusion (g z) = j z := by
    exact (congrArg U.inclusion (Q.compactBottomLayerGeneratorComoduleHom_apply hC hB Z z)).trans
      (Q.compactBottomLayerOppositeIso_generator hC hB Z z)
  have hbase (v w : Z.V) :
      (Q.oppositeInducedCompactHermitianForm hC Z hreal HA).toForm (g v) (g w) = bZ.toForm v w := by
    change HA.toForm (U.inclusion (g v)) (U.inclusion (g w)) = bZ.toForm v w
    exact (congrArg₂ (fun x y ↦ HA.toForm x y) (hg v) (hg w)).trans (hgen v w)
  have hAve := Q.hasNormalizedAveragedCoefficientPairing_of_generator hC hB Z T
    S hS j₀ hj₀ hreal φ bZ HA hbase
  have hCocycle : Q.HasNormalizedBottomLayerCocyclePairing hC hB Z T S hS j₀ hj₀ hreal φ bZ HA :=
    Q.hasNormalizedBottomLayerCocyclePairing_of_averagedCoefficient hC hB
      Z T S hS j₀ hj₀ hreal φ bZ HA hAve
  have hExt := Q.hasNormalizedBottomLayerExtPairing_of_cocycle D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ hE₀ hCocycle
  have hIncoming := Q.normalizedBottomLayerIncomingPairing D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ hExt
  have hLevi := Q.normalizedBottomLayerIncomingPairing_levi D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ hIncoming hT bT hnd
  exact Q.normalizedBottomLayerLeviPairing_quotient D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ Z T hreal φ bZ HA E₀ bT hnd hp hLevi

end ClassicalFPP.ProperThetaStableParabolic
