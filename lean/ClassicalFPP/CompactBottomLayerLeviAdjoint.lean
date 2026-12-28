import ClassicalFPP.CompactBottomLayerIncomingPairing
import ClassicalFPP.CompactBottomLayerCoefficientHom
import ClassicalFPP.FiniteHermitianDualIso

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  bernsteinCompactHomIsoRelativeHomology zuckermanCompactHomIsoProjective
  relativePairTensorCochainIso compactLeviUntwistedDualityCyclesMap
  projectiveHomologyIsoExt injectiveHomologyIsoExt hermitianExtTransposeEquiv
  restrictedHermitianDual_injectiveResolution zuckermanDerivedHomIso
  hermitianInductionComparison completedRestrictionDualIso derivedHermitianComparisonNatIso
  derivedHermitianExtHomEquiv bernsteinDerivedFormMap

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
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
  (HA : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
    (Q.ambientPairConjugation hreal))

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "N" => Q.compactOppositeNilradical
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "ℓ" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hℓ" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "hℓ₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "Tr" => restrictCompact (r) T

local instance leviAdjointRestrictedFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance leviAdjointInjectives : EnoughInjectives (Representations.{u} (MP)) := enoughInjectives (hM)
variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
local instance leviAdjointHasExt : HasExt.{u} (Representations.{u} (MP)) :=
  @hasExt_of_enoughInjectives (Representations.{u} (MP)) _ _
    (inferInstanceAs (LocallySmall.{u} (Representations.{u} (MP)))) _

local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "HD" => restrictedHermitianDualFunctor (γ) hB (hM)
local notation "V" => Functor.obj (HD) (op (UM))
local notation "JX" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (hH) (UM) (ℓ) (hℓ) (hℓ₁)
local notation "MX" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JX))
  ℂ (Functor.obj (HD) (op (Tr)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] inverseHermitianExtCocycleTest inverseHermitianExtCocycleCoefficient

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "IH" => restrictedHermitianDual_injectiveResolution (γ) hB (hM)
  (ℓ) (hℓ) (hℓ₁) (UM) (JX)
local notation "Γ" => zuckermanFunctor (Q := (MP)) (hK) Q.restriction.toCoalgHom.toLinearMap
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (IH))
local notation "χ" ψ => Iso.hom (projectiveHomologyIsoExt (R := ℂ) (JX)
  (Functor.obj (HD) (op (Tr))) Q.degree) (HomologicalComplex.homologyπ (MX) Q.degree ψ)
local notation "Coeff" β => inverseHermitianExtCocycleCoefficient
  D hD hDfin S hS hSfin (r) (hK) (hM) (γK) hC (γ) hB
  (ℓ) (hℓ) (hℓ₁) (fun _ ↦ rfl)
  (fun c ↦ Eq.symm (Q.compactLeviCoordinateConjugation_apply hreal c))
  (UM) (JX) Q.degree T β

local notation "Gen" => Q.compactBottomLayerIncomingCoefficient S hS hC hB j₀ hj₀ Z
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

/-- The actual incoming reciprocity coefficient is the adjoint of the
original normalized Levi coefficient map for the given Hermitian forms. -/
theorem compactBottomLayerIncomingCoefficient_leviAdjoint
    (bT : T.InvariantHermitianForm (γK)) (hbT : bT.toForm.Nondegenerate)
    (ψ : (MX).cycles Q.degree) (β : T ⟶ (IC).cycles Q.degree)
    (q : Chains (N) (CY).V Q.degree)
    (hcoef : ∀ (x : ((JX).complex.X Q.degree).V) (t : T.V),
      restrictedHermitianEvaluation T (γK) hC (hK) (linearMap (Coeff β) x) t =
        restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ) x) t)
    (hgen :
      letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
        rationalChainComodule (cN) (CY).coaction Q.degree
      ∀ (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) (t : T.V),
        restrictedHermitianEvaluation (Tr) (γ) hB (hM)
          (linearMap ((MX).iCycles Q.degree ψ) (Gen w z)) t =
            conj (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
              (w ⊗ₜ[ℂ] z) t (CompactHecke.averageAtTrivial S hS j₀ q))) :
    letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
    letI : TauCeti.Comodule ℂ B (U) := cU
    ∀ (w : ⋀[ℂ]^Q.degree (N)) (z : Z.V) (t : T.V),
      bT.toForm t (linearMap (finiteInvariantHermitianDualIso T (γK) hC (hK) bT hbT).inv
        (linearMap (Coeff β) (Gen w z))) =
      (bS) ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t)
        (w ⊗ₜ[ℂ] z) := by
  letI : TauCeti.Comodule ℂ B (Tr).V := (Tr).coaction
  letI : TauCeti.Comodule ℂ B (U) := cU
  letI : TauCeti.Comodule ℂ B (Chains (N) (CY).V Q.degree) :=
    rationalChainComodule (cN) (CY).coaction Q.degree
  intro w z t
  calc
    _ = restrictedHermitianEvaluation T (γK) hC (hK) (linearMap (Coeff β) (Gen w z)) t :=
      finiteInvariantHermitianDualIso_inv_evaluation T (γK) hC (hK) bT hbT
        (linearMap (Coeff β) (Gen w z)) t
    _ = restrictedHermitianEvaluation (Tr) (γ) hB (hM)
        (linearMap ((MX).iCycles Q.degree ψ) (Gen w z)) t := hcoef (Gen w z) t
    _ = conj (Q.compactBottomLayerCoefficientEvaluation hC hB Z T hreal φ bZ
        (w ⊗ₜ[ℂ] z) t (CompactHecke.averageAtTrivial S hS j₀ q)) := hgen w z t
    _ = conj ((bS) (w ⊗ₜ[ℂ] z)
        ((Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀ q).toLinearMap t)) :=
      congrArg conj (Q.compactBottomLayerAveragedCoefficientHom_evaluation hC hB Z T S hS j₀ hj₀
        hreal φ bZ (w ⊗ₜ[ℂ] z) t q)
    _ = _ := (Q.compactBottomLayerCoefficientSourceForm_symm hC hB hreal Z φ bZ).eq _ _

end ClassicalFPP.ProperThetaStableParabolic
